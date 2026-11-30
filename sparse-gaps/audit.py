"""Validate the exhaustiveness and signs of every finite tree; compact it to bits.

For each orbit also recompute the most nearly inconclusive leaf and selected 
leaves with the separate, arbitrary-precision rational shell implementation.
"""
from pathlib import Path
from collections import defaultdict
from itertools import combinations
import hashlib, json, mmap, re, csv, sys
import finite_cover as exact

ROOT=Path(__file__).resolve().parent
STREAMS=['pairs','triples','four','six_all','f4_12','f4_14','f4_16','f4_18','n8all']
EXPECT={2:[4,6,8,10],3:[4,6,8,10,12,14,16],4:[6,8,10,12,14,16,18],5:[6],7:[8]}
WORDS=re.compile(rb'-?\d+')

def orbit_independently(n,marks):
    gaps=tuple((marks[(i+1)%len(marks)]-v)%n for i,v in enumerate(marks))
    reverse=gaps[::-1]
    return min(x[i:]+x[:i] for x in (gaps,reverse) for i in range(len(x)))

def samples(n,marks,paths):
    m=len(marks)
    masks=exact.masks_for(n,marks)
    minima=[]
    for path in sorted(set(paths)):
        cell=[(0,exact.GRID)]*m
        for d,char in enumerate(bin(path)[3:]):
            axis=d%m;lo,hi=cell[axis];mid=(lo+hi)//2
            assert hi-lo>=2
            cell[axis]=(lo,mid) if char=='0' else (mid,hi)
        val=exact.box_lower(n,exact.GRID**(m-1),masks,cell)
        assert val>0,(n,marks,path,val)
        minima.append(val)
    return len(minima),min(minima)

def audit(directory):
    groups=defaultdict(set); lines=[];stat=defaultdict(lambda:[0,0,0])
    filename=directory/'finite_trees.bin'
    with filename.open('wb') as out:
        for name in STREAMS:
            with (directory/(name+'.json')).open('rb') as f,mmap.mmap(f.fileno(),0,access=mmap.ACCESS_READ) as buf:
                loc=0
                while (beg:=buf.find(b'{',loc))>=0:
                    end=buf.find(b'}',beg)
                    head=buf.find(b'"nodes":[',beg,end)+len(b'"nodes":[')
                    tail=buf.find(b']',head,end)
                    assert beg<head<tail<end
                    meta=json.loads(buf[beg:head]+buf[tail:end+1])
                    loc=end+1;n=meta['period'];m=meta['dimension'];marks=tuple(meta['marks'])
                    orbit=orbit_independently(n,marks)
                    assert orbit not in groups[n,m]
                    groups[n,m].add(orbit)
                    pending=[1];low=None;leaf_count=deep=bit_count=0;byte=0;packed=bytearray();paths=[]
                    for word in WORDS.finditer(buf,head,tail):
                        v=int(word[0]);path=pending.pop();d=path.bit_length()-1
                        byte |= (v>0) << (bit_count%8)
                        bit_count+=1
                        if not bit_count%8:
                            packed.append(byte);byte=0
                        if v>0:
                            leaf_count+=1;deep=max(deep,d)
                            if low is None or v<low:
                                low=v;argmin=path
                            if leaf_count in (1,2,17,101,1001):paths.append(path)
                            last=path
                        else:
                            assert -v==d%m
                            pending.extend((2*path+1,2*path))
                    if bit_count%8:packed.append(byte)
                    assert not pending and (leaf_count,low,deep)==(meta['leaves'],meta['minimum'],meta['max_depth'])
                    assert bit_count==2*leaf_count-1
                    samples_n,low_sample=samples(n,marks,paths+[last,argmin])
                    off=out.tell();out.write(packed)
                    signed_hash=hashlib.sha256(memoryview(buf)[head:tail]).hexdigest()
                    lines.append([n,m,' '.join(map(str,marks)),name,leaf_count,deep,low,argmin,samples_n,
                                  low_sample,off,len(packed),bit_count,signed_hash])
                    t=stat[m];t[0]+=1;t[1]+=leaf_count;t[2]+=samples_n
            print(name,'audited',flush=True)
    assert set(groups)=={(n,m) for m,vals in EXPECT.items() for n in vals}
    for (n,m),orbits in groups.items():
        nominal={orbit_independently(n,x) for x in combinations(range(n),m)}
        assert nominal==orbits
    with (directory/'finite_summary.csv').open('w',newline='') as f:
        writer=csv.writer(f,lineterminator='\n')
        writer.writerow('N m marks implementation leaves depth min_Q argmin_path independent_checks independent_min_Q byte_offset byte_length bits sha256_margin_stream'.split())
        writer.writerows(lines)
    print('m : orbit count, leaf cells, independent recalculations')
    for m in sorted(stat):print(m,*stat[m])
    print('total',len(lines),sum(x[4] for x in lines),sum(x[8] for x in lines))
    print('tree bytes',filename.stat().st_size,'sha256',hashlib.sha256(filename.read_bytes()).hexdigest())
if __name__=='__main__':
    audit(ROOT)
