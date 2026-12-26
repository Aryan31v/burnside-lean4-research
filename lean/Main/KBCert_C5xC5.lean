/- Auto-generated confluent Knuth-Bendix rewriting system for C5xC5 (12 rules) -/
namespace KBCert_C5xC5

def rules : List (List Nat × List Nat) := [
  ([0, 1], []),
  ([1, 0], []),
  ([2, 3], []),
  ([3, 2], []),
  ([2, 0], [0, 2]),
  ([2, 1], [1, 2]),
  ([3, 0], [0, 3]),
  ([3, 1], [1, 3]),
  ([0, 0, 0], [1, 1]),
  ([1, 1, 1], [0, 0]),
  ([2, 2, 2], [3, 3]),
  ([3, 3, 3], [2, 2])
]

def shortlexLt (u v : List Nat) : Bool :=
  u.length < v.length || (u.length == v.length && u < v)

def allStrictlyReducing : Bool :=
  rules.all (fun (l, r) => shortlexLt r l)

def numRules : Nat := rules.length

theorem reducing_valid : allStrictlyReducing = true := by native_decide

end KBCert_C5xC5
