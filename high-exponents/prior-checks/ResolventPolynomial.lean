prelude
import Init.Prelude

/-! Coefficient-by-coefficient audit of the rational Taylor remainder used at
    every real interpolation point. A polynomial is an expanded list of
    monomials with natural coefficients represented by multiplicity. The code
    for x^a j^b s^c is a + 16b + 256c. Both sides have total degree <= 4, so
    different monomials have different codes. Positive and negative terms have
    been moved to opposite sides. Sorting gives canonical coefficient lists. -/
namespace ResolventPolynomial
abbrev P := List Nat

def atom (n : Nat) : P := List.cons n List.nil
def plus : P → P → P
  | List.nil, q => q
  | List.cons a p, q => List.cons a (plus p q)

def shift (a : Nat) : P → P
  | List.nil => List.nil
  | List.cons b q => List.cons (Nat.add a b) (shift a q)

def prod : P → P → P
  | List.nil, _ => List.nil
  | List.cons a p, q => plus (shift a q) (prod p q)

def ins (a : Nat) : P → P
  | List.nil => atom a
  | List.cons b q =>
      match Nat.ble a b with
      | true => List.cons a (List.cons b q)
      | false => List.cons b (ins a q)

def sort : P → P
  | List.nil => List.nil
  | List.cons a p => ins a (sort p)

def x := atom 1
def j := atom 16
def s := atom 256
def xx := prod x x
def jj := prod j j
def twice (p : P) := plus p p
def twiceJX := twice (prod j x)
def denomX := plus xx s
def denomJ := plus jj s

-- (j²+s)² - (x²+s)(j²+s) + 2j(x-j)(x²+s)
-- equals (x-j)²(j²+2jx-s). Split both sides into unsigned polynomials.
def left : P :=
  plus (prod denomJ denomJ)
    (plus (prod twiceJX denomX)
      (plus (prod (plus xx jj) s) (prod twiceJX (plus jj twiceJX))))
def right : P :=
  plus (prod denomX denomJ)
    (plus (prod (twice jj) denomX)
      (plus (prod (plus xx jj) (plus jj twiceJX)) (prod twiceJX s)))

theorem resolventTaylorCoefficients : Eq (sort left) (sort right) := rfl
#print axioms resolventTaylorCoefficients
end ResolventPolynomial
