/- Auto-generated Todd-Coxeter coset table certificate for C5 (order 5) -/
namespace Cert_C5

def numCosets : Nat := 5
def numCols : Nat := 2

def table : Array (Array Nat) := #[
  #[1, 2],
  #[3, 0],
  #[0, 4],
  #[4, 1],
  #[2, 3]
]

def relators : List (List Nat) := [[0, 0, 0, 0, 0]]

def step (c col : Nat) : Nat :=
  (table.getD c #[]).getD col c

def applyWord (c : Nat) (w : List Nat) : Nat :=
  w.foldl step c

def checkRowBounds : Bool :=
  table.size == numCosets && table.all (fun row => row.size == numCols && row.all (· < numCosets))

def checkInverses : Bool :=
  (List.range numCosets).all (fun c =>
    (List.range (numCols / 2)).all (fun g =>
      let a := 2 * g; let b := 2 * g + 1
      step (step c a) b == c && step (step c b) a == c))

def checkRelators : Bool :=
  (List.range numCosets).all (fun c =>
    relators.all (fun r => applyWord c r == c))

def isValid : Bool := checkRowBounds && checkInverses && checkRelators

theorem cert_valid : isValid = true := by native_decide

end Cert_C5
