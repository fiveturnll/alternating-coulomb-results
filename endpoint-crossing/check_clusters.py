"""Independent coordinate checks on separated clusters, using exact charge sums."""
from itertools import product
from rational import Q, PH, PL, powers


def run():
    count = 0
    for length in range(7):
        for gaps in product((Q(1), Q(111,100), Q(3,2), Q(16), Q(23)), repeat=length):
            if any(max(x,y) < 16 for x,y in zip(gaps,gaps[1:])):
                continue
            n = length+1
            sites = [Q(0)]
            for g in gaps:
                sites.append(sites[-1]+g)
            groups = [[0]]
            for j,g in enumerate(gaps,1):
                if g < 16:
                    groups[-1].append(j)
                else:
                    groups.append([j])
            assert all(len(c) in (1,2) for c in groups)
            distances = {(i,j): sites[j]-sites[i] for i in range(n) for j in range(i+1,n)}
            coul = sum(((-1)**(j-i))/x for (i,j),x in distances.items())
            internal = sum(-1/(sites[g[1]]-sites[g[0]]) for g in groups if len(g)==2)
            block = Q(0)
            loads = [Q(0) for _ in groups]
            for i,a in enumerate(groups):
                for j in range(i+1,len(groups)):
                    b = groups[j]
                    cross = sum(Q((-1)**(v-u),distances[u,v]) for u in a for v in b)
                    block += cross
                    if len(a)==len(b)==2:
                        loads[i] += abs(cross)
                        loads[j] += abs(cross)
            assert internal+block == coul
            for g,load in zip(groups,loads):
                if len(g)==2:
                    width=sites[g[1]]-sites[g[0]]
                    assert load <= 2*width/(16*(16+width))
            # This checks p times the energy excess, using both endpoints of r2.
            half=Q(n,2)
            slope=half+coul
            lower=sum(powers(x,-PH)[0] for x in distances.values()) - half
            assert lower + min(PL*slope,PH*slope)>=0
            count+=1
    print('Independent rational coordinate checks for separated clusters:', count, 'finite open arrays.')


if __name__ == '__main__':
    run()
