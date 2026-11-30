"""Generate the Lean integer comparisons and the finite rectangles for two gaps."""
from fractions import Fraction
from pathlib import Path
import csv
import json
from finite_cover import GRID,SCALE,masks_for,box_lower

ROOT=Path(__file__).resolve().parent

def tick(s):
    q=40*Fraction(s)
    assert q.denominator==1
    return q.numerator

def sparse():
    rows=list(csv.reader((ROOT/'sparse.csv').open()))
    cross=[int(x[1]) for x in csv.reader((ROOT/'cross.csv').open())]
    lines=['''prelude
import Init.Prelude
namespace SparseChain
structure Row where
  lo : Nat
  hi : Nat
  upperU : Nat
  d1 : Nat
  d2 : Nat
  d3 : Nat
def scale : Nat := 1208925819614629174706176
abbrev marg (c d u : Nat) : Prop :=
  LT.lt (Nat.mul c (Nat.mul u u)) (Nat.mul 1000 (Nat.mul scale d))
def correct (r : Row) : Prop :=
  And (marg 168 r.d1 r.upperU) (And (marg 249 r.d2 r.upperU) (marg 268 r.d3 r.upperU))
inductive Covers : Nat → List Row → Prop where
  | tail (r : Row) : Eq r.hi 0 → correct r → Covers r.lo (List.cons r List.nil)
  | next (r : Row) {rs : List Row} : LT.lt r.lo r.hi → correct r → Covers r.hi rs →
      Covers r.lo (List.cons r rs)
''']
    for i,(lo,hi,u,*ds) in enumerate(rows):
        h=tick(hi) if hi!='infinity' else 0
        lines.append(f'def r{i} : Row := Row.mk {tick(lo)} {h} {u} '+' '.join(ds))
        lines.append(f'theorem ok{i} : correct r{i} := And.intro (of_decide_eq_true rfl) (And.intro (of_decide_eq_true rfl) (of_decide_eq_true rfl))')
    for i in reversed(range(len(rows))):
        lim=i==len(rows)-1
        lines.append(f'def rs{i} : List Row := List.cons r{i} '+('List.nil' if lim else f'rs{i+1}'))
        rhs=f'Covers.tail r{i} rfl ok{i}' if lim else f'Covers.next r{i} (of_decide_eq_true rfl) ok{i} cov{i+1}'
        lines.append(f'theorem cov{i} : Covers {tick(rows[i][0])} rs{i} := {rhs}')
    lines.append('theorem scalar_cover : Covers 0 rs0 := cov0')
    for i,(k,c,ratio) in enumerate(zip([69,116,135],[168,249,268],[(1,5),(3,10),(1,3)]),1):
        a,b=ratio
        lines.append(f'theorem cross{i} : LT.lt (Nat.mul {k} scale) (Nat.mul 1000 {cross[i-1]}) := of_decide_eq_true rfl')
        lines.append(f'theorem effective{i} : LT.lt (Nat.mul 2000 {a}) (Nat.mul {b} (Nat.add (Nat.mul 2 {c}) {k})) := of_decide_eq_true rfl')
    lines.extend(['#print axioms scalar_cover']+[f'#print axioms cross{i}\n#print axioms effective{i}' for i in range(1,4)]+['end SparseChain'])
    (ROOT/'Sparse.lean').write_text('\n'.join(lines)+'\n')

def pairs():
    data=json.loads((ROOT/'pairs.json').read_text())
    lines=['''prelude
import Init.Prelude
namespace PairRectangles
/- Signs are tested from separately accumulated positive and negative contributions.
All rectangle endpoints are ticks of 1/262144; they bind the proof to the data. -/
inductive Tree where
  | leaf (pos neg : Nat) : Tree
  | splitT (mid : Nat) (left right : Tree) : Tree
  | splitR (mid : Nat) (left right : Tree) : Tree
inductive Covered : Nat → Nat → Nat → Nat → Tree → Prop where
  | leaf (a b c d pos neg : Nat) : LT.lt neg pos →
      Covered a b c d (Tree.leaf pos neg)
  | splitT {a b c d mid : Nat} {left right : Tree} :
      Eq (Nat.mul 2 mid) (Nat.add a b) → LT.lt a mid → LT.lt mid b →
      Covered a mid c d left → Covered mid b c d right →
      Covered a b c d (Tree.splitT mid left right)
  | splitR {a b c d mid : Nat} {left right : Tree} :
      Eq (Nat.mul 2 mid) (Nat.add c d) → LT.lt c mid → LT.lt mid d →
      Covered a b c mid left → Covered a b mid d right →
      Covered a b c d (Tree.splitR mid left right)
''']
    for case in data:
        n=case['period'];marks=case['marks'];stream=iter(case['nodes']);ix=0
        masks=masks_for(n,marks)
        prefix=f'n{n}d{marks[1]}'
        def node(box,depth):
            nonlocal ix
            key=prefix+'x'+str(ix); ix+=1
            out=next(stream)
            (a,b),(c,d)=box
            if out>0:
                pos,neg=box_lower(n,GRID,masks,box,account=True)
                assert pos-neg==out
                tree=f'Tree.leaf {pos} {neg}'
                proof=f'Covered.leaf {a} {b} {c} {d} {pos} {neg} (of_decide_eq_true rfl)'
            else:
                dim=-out;assert dim==depth%2
                lo,hi=box[dim]; mid=(lo+hi)//2
                children=[]
                for interval in [(lo,mid),(mid,hi)]:
                    sub=box.copy();sub[dim]=interval
                    children.append(node(sub,depth+1))
                u,v=children; split='splitT' if dim==0 else 'splitR'
                tree=f'Tree.{split} {mid} {u} {v}'
                proof=f'Covered.{split} rfl (of_decide_eq_true rfl) (of_decide_eq_true rfl) ok{u} ok{v}'
            lines.append(f'def {key} : Tree := {tree}')
            lines.append(f'theorem ok{key} : Covered {a} {b} {c} {d} {key} := {proof}')
            return key
        root=node([(0,GRID),(0,GRID)],0)
        assert next(stream,None) is None
        lines.append(f'theorem cover_{prefix} : Covered 0 {GRID} 0 {GRID} {root} := ok{root}')
        lines.append(f'#print axioms cover_{prefix}')
    lines.append('end PairRectangles')
    (ROOT/'Pairs.lean').write_text('\n'.join(lines)+'\n')
if __name__=='__main__':
    sparse()
    pairs()
