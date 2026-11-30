import ChainData

namespace ChainCertificate

-- Lists store coefficients from the constant term upwards.
def plus : List Int → List Int → List Int
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a+b) :: plus p q

def scale (a : Int) : List Int → List Int
  | [] => []
  | b :: q => (a*b) :: scale a q

def linear (a b : Int) (q : List Int) : List Int :=
  plus (scale a q) (0 :: scale b q)

-- U/V represents P((l+r*t)/(d+d*t)); V=(d+d*t)^(length P).
def transform (l r d : Int) : List Int → List Int × List Int
  | [] => ([0], [1])
  | a :: p =>
    let z := transform l r d p
    let v := linear d d z.2
    (plus (linear l r z.1) (scale a v), v)

def positiveCoefficients (p : List Int) : Bool :=
  !p.isEmpty && p.all (fun a => decide (0 < a))

def check (p : List Int) (l r d : Int) : Bool :=
  positiveCoefficients (transform l r d p).1

def sumInt : List Int → Int
  | [] => 0
  | a :: p => a + sumInt p

set_option maxRecDepth 50000
set_option maxHeartbeats 4000000

theorem quarticFirst : check quartic 0 1 2 = true := by decide
theorem quarticSecond : check quartic 2 3 4 = true := by decide
theorem quarticThird : check quartic 3 4 4 = true := by decide
theorem fractionalFirst : check fractional 0 1 2 = true := by decide
theorem fractionalSecond : check fractional 1 2 2 = true := by decide
theorem quarticAtOne : 0 < sumInt quartic := by decide
theorem fractionalAtOne : 0 < sumInt fractional := by decide

#print axioms quarticFirst
#print axioms quarticSecond
#print axioms quarticThird
#print axioms fractionalFirst
#print axioms fractionalSecond
#print axioms quarticAtOne
#print axioms fractionalAtOne
end ChainCertificate
