// Independent integer verifier for the compact dyadic trees in finite_trees.bin.
// It reads only the shape of each split tree and recomputes every energy sign.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using I=std::int64_t;
using W=__int128_t;
constexpr I S=I(1)<<26;
constexpr int limit=20;
using Boxes=std::array<std::pair<I,I>,limit>;
I down(I a,I b){return a>=0?a/b:-((-a+b-1)/b);}
I up(I a,I b){return -down(-a,b);}
struct Window{int mask,multiplicity;};
struct Interval{I lo,hi,wlo,whi;};
struct Verifier {
    int n,m,last; std::array<int,limit> marked{};
    std::array<std::vector<Window>,limit> groups;
    std::array<std::vector<Interval>,limit> intervals;
    std::vector<unsigned char> bits;
    std::uint64_t bitlimit,at=0,leaves=0,outer=0,refinements=0;
    I min40=std::numeric_limits<I>::max();
    Verifier(int period,std::vector<int> const &sites,std::vector<unsigned char> bytes,std::uint64_t count):
        n(period),m(sites.size()),last(4*n),bits(std::move(bytes)),bitlimit(count) {
        for (int i=0;i<m;++i) marked[sites[i]]=1<<i;
        for (int j=1;j<n;++j) {
            std::array<int,1<<8> counts{};
            for(int a=0;a<n;++a) {
                int mask=0;
                for(int k=0;k<j;++k) mask|=marked[(a+k)%n];
                ++counts[mask];
            }
            for(int mask=0;mask<(1<<m);++mask) if(counts[mask])groups[j].push_back({mask,counts[mask]});
            intervals[j].resize(groups[j].size());
        }
    }
    // Evaluate a selected barycentric subset at the monotone vertex by
    // iterating through the conditional fractions from right to left.
    I weight(int mask,Boxes const &box,bool lower) const {
        I v=(mask & (1<<(m-1)))? S:0;
        for(int i=m-2;i>=0;--i) {
            bool include=mask & (1<<i);
            I u=(include==lower)?box[i+1].first:box[i+1].second;
            I prod=(S-u)*v;
            v=(include?u:0)+(lower?prod/S:up(prod,S));
        }
        return v;
    }
    I evaluate(Boxes const &box) {
        auto [t0,t1]=box[0]; I worst=0;
        for(int j=1;j<n;++j) {
            I sum=0;
            for(std::size_t l=0;l<groups[j].size();++l) {
                auto [mask,count]=groups[j][l];
                I u=n*weight(mask,box,true)-j*S, v=n*weight(mask,box,false)-j*S;
                I wmin=(u<=0 && v>=0)?0:std::min(u*u,v*v)/S;
                I wmax=up(std::max(u*u,v*v),S);
                intervals[j][l]={down(u*(u<0?t1:t0),S),up(v*(v>0?t1:t0),S),count*wmin,count*wmax};
                sum+=count*wmax;
            }
            if (j%2) worst=std::max(worst,sum);
        }
        I tail_denom=4*I(last)*(last-n);
        W balance=-(W(worst)*S+tail_denom-1)/tail_denom;
        for(int k=1;k<=last;++k) {
            I kk=I(k)*k,ik=S/k;
            for(auto [v,V,sqlo,sqhi]:intervals[k%n]) {
                I lo=k*S+v,hi=k*S+V;
                if(lo<0 || hi<=0)throw std::logic_error("distance");
                I ix=std::min(16*S,S*S/hi);
                // 3/k^2 + 2/(kx) + 1/x^2 = (1/k + 1/x)^2 + 2/k^2.
                I sum=ix+ik;
                I a=24*(sum*sum/S+2*(ik*ik/S))/125+(k%2?-S:S);
                I g;
                if(a>=0) g=std::min(32*S,a*S/(kk*hi));
                else {
                    // 4 <= 27*(24/125)*(22/25)^2 gives T/x^3-1/x >= -22/25.
                    g=-up(22*S,25*kk);
                    if(lo>0) g=std::max(g,down(a*S,kk*lo));
                }
                balance+=W(g)*(g>=0?sqlo:sqhi);
            }
        }
        // Express the final independent lower bound in units 2^-40.
        W divisor=W(n)*(S/(I(1)<<20))*(S/(I(1)<<20));
        W q=balance>=0?balance/divisor:-((-balance+divisor-1)/divisor);
        if(q>std::numeric_limits<I>::max() || q<std::numeric_limits<I>::min())throw std::overflow_error("replay bound");
        return I(q);
    }
    void traverse(Boxes &box,int d,bool original) {
        bool terminal=true;
        if(original) {
            if(at>=bitlimit)throw std::logic_error("truncated tree");
            terminal=bits[at/8] & (1<<(at%8));++at;
            if(terminal) ++outer;
        }
        if(terminal) {
            I a=evaluate(box);
            if(a>0) {++leaves;min40=std::min(min40,a);return;}
            ++refinements;
        }
        int i=d%m;auto both=box[i];I mid=(both.first+both.second)/2;
        if(mid==both.first)throw std::logic_error("unproved cell");
        box[i].second=mid;traverse(box,d+1,original&&!terminal);
        box[i]={mid,both.second};traverse(box,d+1,original&&!terminal);
        box[i]=both;
    }
};

int main(int argc,char**argv) {
    if(argc!=2)return 2;
    if(4*125*25*25>27*24*22*22)return 2;
    std::ifstream csv("finite_summary.csv"),data("finite_trees.bin",std::ios::binary);
    if(!csv||!data)return 2;
    std::string line;std::getline(csv,line);
    unsigned matched=0;
    while(std::getline(csv,line)) {
        std::istringstream in(line);std::vector<std::string> f;std::string field;
        while(std::getline(in,field,','))f.push_back(field);
        if(f.size()!=14)throw std::logic_error("summary row");
        if(std::string(argv[1])!="all" && f[3]!=argv[1])continue;
        int n=std::stoi(f[0]),m=std::stoi(f[1]);
        if(m<2||m>7||n<2||n>20||n%2)throw std::logic_error("shape");
        std::vector<int> marks;int i;std::istringstream ms(f[2]);while(ms>>i)marks.push_back(i);
        if(int(marks.size())!=m)throw std::logic_error("marks");
        std::vector<unsigned char> packed(std::stoull(f[11]));
        data.seekg(std::stoull(f[10]));data.read(reinterpret_cast<char*>(packed.data()),packed.size());
        if(!data)throw std::logic_error("bit stream");
        Verifier check(n,marks,std::move(packed),std::stoull(f[12]));
        Boxes root;root.fill({0,S});check.traverse(root,0,true);
        if(check.at!=check.bitlimit || check.outer!=std::stoull(f[4]))throw std::logic_error("count mismatch");
        std::cout<<f[3]<<','<<n<<','<<f[2]<<','<<check.outer<<','<<check.leaves<<','<<check.refinements<<','<<check.min40<<'\n';
        ++matched;
    }
    if(!matched)return 2;
}
