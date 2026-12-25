/- Auto-generated Todd-Coxeter coset table certificate for B25_nilp_class3_collapse_c (order 25) -/
namespace Cert_B25_nilp_class3_collapse_c

def numCosets : Nat := 25
def numCols : Nat := 4

def table : Array (Array Nat) := #[
  #[1, 2, 3, 4],
  #[5, 0, 6, 7],
  #[0, 8, 9, 10],
  #[6, 9, 11, 0],
  #[7, 10, 0, 12],
  #[8, 1, 13, 14],
  #[13, 3, 15, 1],
  #[14, 4, 1, 16],
  #[2, 5, 17, 18],
  #[3, 17, 19, 2],
  #[4, 18, 2, 20],
  #[15, 19, 12, 3],
  #[16, 20, 4, 11],
  #[17, 6, 21, 5],
  #[18, 7, 5, 22],
  #[21, 11, 16, 6],
  #[22, 12, 7, 15],
  #[9, 13, 23, 8],
  #[10, 14, 8, 24],
  #[11, 23, 20, 9],
  #[12, 24, 10, 19],
  #[23, 15, 22, 13],
  #[24, 16, 14, 21],
  #[19, 21, 24, 17],
  #[20, 22, 18, 23]
]

def relators : List (List Nat) := [[0, 0, 0, 0, 0], [2, 2, 2, 2, 2], [0, 2, 0, 2, 0, 2, 0, 2, 0, 2], [0, 3, 0, 3, 0, 3, 0, 3, 0, 3], [0, 2, 1, 3]]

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

end Cert_B25_nilp_class3_collapse_c
