import Mathlib

/-- Cyclic distance for two residues represented in the interval from zero to n minus one. -/
def edTripleDist (n x y : ℕ) : ℕ :=
  let d := (x + n - y) % n
  min d (n - d)

/-- The residues of the progression based at zero, in progression order. -/
def edTripleAp (n g k : ℕ) : List ℕ := (List.range k).map (fun i => i * g % n)

/-- One distance for each unordered pair of distinct positions. -/
def edTriplePairDists (n : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: rest => rest.map (fun y => edTripleDist n x y) ++ edTriplePairDists n rest

def edTripleFamilyDists (n g₁ g₂ g₃ k₁ k₂ k₃ : ℕ) : List ℕ :=
  edTriplePairDists n (edTripleAp n g₁ k₁) ++
  edTriplePairDists n (edTripleAp n g₂ k₂) ++
  edTriplePairDists n (edTripleAp n g₃ k₃)

def edTripleMultiplicities (ds : List ℕ) : List ℕ := (ds.dedup).map (fun d => ds.count d)

private def edTripleDeepCheck (n g₁ g₂ g₃ k₁ k₂ k₃ : ℕ) : Bool :=
  let ms := edTripleMultiplicities (edTripleFamilyDists n g₁ g₂ g₃ k₁ k₂ k₃)
  (List.range' 1 ms.length).all (fun i => ms.count i == 1)

def edTripleIsDeep (n g₁ g₂ g₃ k₁ k₂ k₃ : ℕ) : Prop :=
  edTripleDeepCheck n g₁ g₂ g₃ k₁ k₂ k₃ = true

/-- Individual progressions may coincide, and each contributes its own internal pairs. -/
def edTripleAdmissible (n g₁ g₂ g₃ k₁ k₂ k₃ : ℕ) : Prop :=
  0 < n ∧ 3 ≤ k₃ ∧ k₃ ≤ k₂ ∧ k₂ ≤ k₁ ∧
  Nat.gcd (Nat.gcd (Nat.gcd n g₁) g₂) g₃ = 1 ∧
  (edTripleAp n g₁ k₁).Nodup ∧ (edTripleAp n g₂ k₂).Nodup ∧
  (edTripleAp n g₃ k₃).Nodup ∧ edTripleIsDeep n g₁ g₂ g₃ k₁ k₂ k₃

def edTripleModuli (k₁ k₂ k₃ : ℕ) : Set ℕ :=
  {n | ∃ g₁ g₂ g₃ : ℕ, edTripleAdmissible n g₁ g₂ g₃ k₁ k₂ k₃}

def edTripleInfinite : List (ℕ × ℕ × ℕ) := [(4, 4, 3), (6, 3, 3)]

def edTripleSporadic : List (ℕ × ℕ × ℕ) :=
  [(6, 5, 3), (6, 6, 4), (6, 6, 6), (7, 7, 3), (9, 4, 3), (8, 7, 4),
   (8, 8, 5), (10, 6, 4), (12, 4, 4), (13, 5, 3), (13, 7, 4), (16, 5, 4), (21, 6, 4)]

/-- Dukes and Gaede, Conjecture 1 on p. 14 of INTEGERS 23 (2023), A25. -/
def wishpool_target_prop : Prop :=
  (∀ n g₁ g₂ g₃ k₁ k₂ k₃ : ℕ, edTripleAdmissible n g₁ g₂ g₃ k₁ k₂ k₃ →
    (k₁, k₂, k₃) ∈ (edTripleInfinite ++ edTripleSporadic)) ∧
  (∀ k₁ k₂ k₃ : ℕ, (k₁, k₂, k₃) ∈ edTripleInfinite →
    (edTripleModuli k₁ k₂ k₃).Infinite) ∧
  (∀ k₁ k₂ k₃ : ℕ, (k₁, k₂, k₃) ∈ edTripleSporadic →
    (edTripleModuli k₁ k₂ k₃).Nonempty ∧ (edTripleModuli k₁ k₂ k₃).Finite)
