-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.Combinatorics.ErdosDeepTripleClassificationRefutation

open D5.S3.Combinatorics.ErdosDeepTripleClassificationRefutation
  (cdist apList pairDists familyDists multiplicities IsErdosDeep)

private theorem edTriplePairDists_eq_upstream (n : ℕ) (xs : List ℕ) :
    edTriplePairDists n xs = pairDists n xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [edTriplePairDists, pairDists, edTripleDist, cdist, ih]

private theorem edTripleIsDeep_of_upstream (n g₁ g₂ g₃ k₁ k₂ k₃ : ℕ)
    (hDeep : IsErdosDeep n g₁ g₂ g₃ k₁ k₂ k₃) :
    edTripleIsDeep n g₁ g₂ g₃ k₁ k₂ k₃ := by
  let targetCounts := edTripleMultiplicities (edTripleFamilyDists n g₁ g₂ g₃ k₁ k₂ k₃)
  let upstreamCounts := multiplicities (familyDists n g₁ g₂ g₃ k₁ k₂ k₃)
  have hCounts : targetCounts = upstreamCounts := by
    simp only [targetCounts, upstreamCounts, edTripleMultiplicities, multiplicities,
      edTripleFamilyDists, familyDists, edTripleAp, apList, edTriplePairDists_eq_upstream]
  have hChecked :
      (List.range' 1 upstreamCounts.length).all (fun i => upstreamCounts.count i == 1) = true :=
    hDeep
  show (List.range' 1 targetCounts.length).all (fun i => targetCounts.count i == 1) = true
  rw [hCounts]
  exact hChecked

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  apply D5.S3.Combinatorics.ErdosDeepTripleClassificationRefutation.result
  intro n g₁ g₂ g₃ k₁ k₂ k₃ hk₃ h₃₂ h₂₁ hBound hGcd h₁ h₂ h₃ hDeep
  have hn : 0 < n := by
    by_cases hzero : n = 0
    · have hk₁ : k₁ ≤ 1 := by simpa [hzero] using hBound
      omega
    · exact Nat.pos_of_ne_zero hzero
  have hValid : edTripleAdmissible n g₁ g₂ g₃ k₁ k₂ k₃ :=
    ⟨hn, hk₃, h₃₂, h₂₁, hGcd, h₁, h₂, h₃,
      edTripleIsDeep_of_upstream n g₁ g₂ g₃ k₁ k₂ k₃ hDeep⟩
  change (k₁, k₂, k₃) ∈ (edTripleInfinite ++ edTripleSporadic)
  exact h.1 n g₁ g₂ g₃ k₁ k₂ k₃ hValid
