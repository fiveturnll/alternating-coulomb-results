"""Exact adaptive dyadic proof on the closed boxes of finite-period shapes.

Bounds the coefficient after dividing the dimensionless energy difference by
t^2. Each integer below is a directed lower estimate, in units 2^-40.
"""
from collections import Counter
from itertools import product, combinations
from pathlib import Path
import argparse
import json
import time

if not __debug__:
    raise RuntimeError("Use Python with assertions enabled.")

GRID = 1 << 18
SCALE = 1 << 40
HALF_PERIODS = 4

def masks_for(n, marks):
    """How many starting particles see a given marked subset in j steps?"""
    ans = [[]]
    for j in range(1,n):
        masks = Counter(tuple(i for i,s in enumerate(marks) if (s-start)%n < j)
                        for start in range(n))
        ans.append(tuple(masks.items()))
    return ans

def vertices(params):
    """Stick-breaking barycentric weights; common denominator GRID^(m-1)."""
    for choice in product(*params):
        remain, weight = 1, []
        for x in choice:
            weight = [v*GRID for v in weight]
            weight.append(remain*x)
            remain *= GRID-x
        yield weight+[remain]

def pattern_bounds(n, den, masks, params):
    weights = list(vertices(params))
    ans = [[]]
    for j,group in enumerate(masks[1:],1):
        rows = []
        for mask,count in group:
            vals = [n*sum(w[i] for i in mask)-j*den for w in weights]
            a,b = min(vals),max(vals)
            if a==0 and b==0:
                continue
            sq_low = 0 if a<=0<=b else min(a*a,b*b)
            rows.append((count,a,b,sq_low,max(a*a,b*b)))
        ans.append(rows)
    return ans

def box_lower(n, den, masks, box, periods=HALF_PERIODS, account=False):
    t_lo,t_hi = box[0]
    full = GRID*den
    patterns = pattern_bounds(n,den,masks,box[1:])
    residues, worst = [[]], 0
    for j,rows in enumerate(patterns[1:],1):
        packed, sum_sq = [], 0
        for count,lo,hi,sq_min,sq_max in rows:
            xl = lo*(t_hi if lo<0 else t_lo)
            xh = hi*(t_hi if hi>0 else t_lo)
            packed.append((xl,xh,count*sq_min,count*sq_max))
            sum_sq += count*sq_max
        if j%2:
            worst=max(worst,sum_sq)
        residues.append(packed)
    M = n*periods
    # Odd tail against (1-N/M)^(-1) k^-3. The sum of odd terms past M
    # is bounded by 1/(4 M^2) by midpoint convexity (M is even).
    total = (-SCALE*worst)//(n*den**2*4*M*(M-n))
    positive, negative = 0, -total
    prefactor = n*den**2
    for k in range(1,M+1):
        sign = -1 if k%2 else 1
        k2, kfull = k*k, k*full
        for xl,xh,s2lo,s2hi in residues[k%n]:
            A,B = kfull+xl, kfull+xh
            assert A>=0 and B>0
            # bracket = (24/125)(3/k^2 + 2/(kx) + 1/x^2) + sign
            num = (72+sign*125*k2)*B*B + 24*kfull*(2*B+kfull)
            base = 125*k2*B*B
            if num >= 0:
                num *= full
                div = base*k2*B
                square = s2lo
            else:
                num *= full
                div = base*k2*A
                if A==0 or num*k2 < -div:
                    num,div = -1,k2
                square = s2hi
            item = (SCALE*square*num)//(prefactor*div)
            total += item
            if account:
                positive += max(0,item)
                negative += max(0,-item)
    if account:
        assert positive-negative==total
        return positive,negative
    return total

def solve(n,marks):
    m=len(marks)
    den = GRID**(m-1)
    masks = masks_for(n,marks)
    nodes=[]
    minima=[]
    depthmax=0
    def visit(box, depth):
        nonlocal depthmax
        depthmax=max(depthmax,depth)
        low=box_lower(n,den,masks,box)
        if low>0:
            nodes.append(low)
            minima.append(low)
            return
        axis=depth%m
        a,b=box[axis]
        if b-a<2:
            raise ArithmeticError((n,marks,box,low))
        mid=(a+b)//2
        nodes.append(-axis)
        for interval in ((a,mid),(mid,b)):
            child=box.copy()
            child[axis]=interval
            visit(child,depth+1)
    visit([(0,GRID)]*m,0)
    return dict(period=n,marks=marks,dimension=m,nodes=nodes,
                minimum=min(minima),leaves=len(minima),max_depth=depthmax)

def orbit(n,marks):
    return min(tuple(sorted((sgn*(m-origin))%n for m in marks))
               for sgn in (-1,1) for origin in marks)

def reps(n,m):
    return sorted({orbit(n,(0,)+tail) for tail in combinations(range(1,n),m-1)})

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--marks',type=int,required=True)
    parser.add_argument('--periods',type=int,nargs='+',required=True)
    parser.add_argument('--output',type=Path,required=True)
    args=parser.parse_args()
    data=[]
    for n in args.periods:
        for marks in reps(n,args.marks):
            start=time.monotonic()
            case=solve(n,marks)
            print(n,marks,'leaves',case['leaves'],'min',case['minimum'],'depth',case['max_depth'],
                  'seconds', round(time.monotonic()-start,2),flush=True)
            data.append(case)
            args.output.write_text(json.dumps(data,separators=(',',':'))+'\n')
if __name__=='__main__':
    main()
