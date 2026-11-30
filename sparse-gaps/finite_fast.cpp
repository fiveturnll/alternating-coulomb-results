// Finite-period interval proof. All bounds use directed integer rounding.
// Build with c++ -O3 -std=c++17 finite_fast.cpp -o finite_fast.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <map>
#include <set>
#include <stdexcept>
#include <utility>
#include <vector>

using Z = std::int64_t;
using Wide = __int128_t;
constexpr Z unit = Z(1) << 20;
constexpr int max_marks = 12;
using Box = std::array<std::pair<Z,Z>, max_marks>;

Z floorq(Z a, Z b) { return (a >= 0) ? a / b : -((-a + b - 1) / b); }
Z ceilq(Z a, Z b) { return -floorq(-a,b); }
struct Pattern {int mask, count;};
struct Bound {Z offset_lo, offset_hi, square_lo, square_hi;};

std::vector<int> canonical(int n, std::vector<int> const &marks) {
    auto best=marks;
    for (int sign: {-1,1}) for (int start: marks) {
        std::vector<int> p;
        for (int x: marks) p.push_back((n+sign*(x-start))%n);
        std::sort(p.begin(),p.end());
        best=std::min(best,p);
    }
    return best;
}

struct Case {
    int n, m, periods;
    std::vector<int> marks;
    std::vector<std::vector<Pattern>> patterns;
    std::vector<Z> log;
    Z minimum = std::numeric_limits<Z>::max();
    int leaves = 0, depth_max = 0;
    Case(int length, std::vector<int> positions, int shells):
        n(length),m(positions.size()),periods(shells),marks(positions),patterns(n) {
        for (int j=1;j<n;++j) {
            std::map<int,int> counts;
            for (int start=0;start<n;++start) {
                int mask=0;
                for (int i=0;i<m;++i) if ((n+marks[i]-start)%n<j) mask|=1<<i;
                ++counts[mask];
            }
            for (auto [mask,count]:counts) patterns[j].push_back({mask,count});
        }
    }
    std::pair<Z,Z> weight_bounds(int mask, Box const &box) const {
        Z lo=(mask>>(m-1) & 1)*unit, hi=lo;
        for (int i=m-2;i>=0;--i) {
            auto [a,b]=box[1+i];
            bool bit=mask>>i & 1;
            // u*bit + (1-u)*s is increasing in s. Its direction in u
            // follows from 0 <= s <= 1 and bit in {0,1}.
            Z u=bit ? a:b, v=bit ? b:a;
            lo=bit*u + (unit-u)*lo/unit;
            hi=bit*v + ceilq((unit-v)*hi,unit);
        }
        return {lo,hi};
    }
    Z lower(Box const &box) const {
        int M=n*periods;
        std::vector<std::vector<Bound>> bounds(n);
        auto [tlo,thi]=box[0];
        Z worst=0;
        for (int j=1;j<n;++j) {
            Z sum_sq=0;
            bounds[j].reserve(patterns[j].size());
            for (auto [mask,c]:patterns[j]) {
                auto [a,b]=weight_bounds(mask,box);
                Z lo=n*a-j*unit, hi=n*b-j*unit;
                Z l=floorq(lo*(lo<0?thi:tlo),unit);
                Z h=ceilq(hi*(hi>0?thi:tlo),unit);
                Z sqlo=lo<=0 && hi>=0 ? 0: std::min(lo*lo,hi*hi)/unit;
                Z sqhi=ceilq(std::max(lo*lo,hi*hi),unit);
                bounds[j].push_back({l,h,c*sqlo,c*sqhi});
                sum_sq+=c*sqhi;
            }
            if (j%2) worst=std::max(worst,sum_sq);
        }
        Wide total=-ceilq(worst*unit,4*Z(M)*(M-n));
        for (int k=1;k<=M;++k) {
            Z ks=Z(k)*k;
            for (auto [l,h,slo,shi]:bounds[k%n]) {
                Z A=k*unit+l, B=k*unit+h;
                assert(A>=0 && B>0);
                // A cap on a positive lower bound remains a lower bound.
                Z ix=std::min(8*unit,unit*unit/B);
                Z bracket=24*((3*unit)/ks+(2*ix)/k+ix*ix/unit)/125;
                bracket+=(k%2 ? -unit:unit);
                Z coef;
                if (bracket>=0) {
                    coef=std::min(16*unit,bracket*unit/(ks*B));
                } else {
                    coef=-ceilq(unit,ks);
                    if (A>0) coef=std::max(coef,floorq(bracket*unit,ks*A));
                }
                total+=Wide(coef)*(coef>=0 ? slo:shi);
            }
        }
        if (total>Wide(std::numeric_limits<Z>::max()) || total<Wide(std::numeric_limits<Z>::min()))
            throw std::overflow_error("accumulated lower bound");
        return floorq(static_cast<Z>(total),n);
    }
    void visit(Box &box, int depth) {
        depth_max=std::max(depth_max,depth);
        Z b=lower(box);
        if (b>0) {log.push_back(b); minimum=std::min(minimum,b); ++leaves; return;}
        int axis=depth%m;
        auto original=box[axis];
        auto [lo,hi]=original;
        if (hi-lo<2) throw std::runtime_error("grid exhausted");
        log.push_back(-axis);
        Z mid=(hi+lo)/2;
        box[axis]={lo,mid}; visit(box,depth+1);
        box[axis]={mid,hi}; visit(box,depth+1);
        box[axis]=original;
    }
    void write() const {
        std::cout<<"{\"period\":"<<n<<",\"dimension\":"<<m<<",\"marks\":[";
        for (int i=0;i<m;++i) std::cout<<(i?",":"")<<marks[i];
        std::cout<<"],\"leaves\":"<<leaves<<",\"minimum\":"<<minimum
                 <<",\"max_depth\":"<<depth_max<<",\"nodes\":[";
        for (size_t i=0;i<log.size();++i) std::cout<<(i?",":"")<<log[i];
        std::cout<<"]}";
    }
};

int main(int argc,char**argv) {
    if (argc!=3) return 2;
    int m=std::atoi(argv[1]),n=std::atoi(argv[2]);
    if (n<2 || n>20 || n%2 || m<2 || m>max_marks || m>=n) return 2;
    bool first=true;
    std::cout<<"[";
    for (int mask=1;mask<(1<<n);mask+=2) {
        if (__builtin_popcount(static_cast<unsigned>(mask))!=m) continue;
        std::vector<int> marks;
        for (int i=0;i<n;++i) if ((mask>>i)&1) marks.push_back(i);
        if (canonical(n,marks)!=marks) continue;
        Case task(n,marks,4);
        Box box;
        box.fill({0,unit});
        task.visit(box,0);
        if (!first) std::cout<<",";
        first=false;
        task.write();
        std::cerr<<n<<" "; for(int i:marks) std::cerr<<i<<",";
        std::cerr<<" leaves "<<task.leaves<<" minimum "<<task.minimum<<"\n";
    }
    std::cout<<"]\n";
}
