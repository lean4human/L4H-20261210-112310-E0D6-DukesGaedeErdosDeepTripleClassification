-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.Combinatorics.ErdosDeepTripleClassificationRefutation

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  apply D5.S3.Combinatorics.ErdosDeepTripleClassificationRefutation.result
  intro n g₁ g₂ g₃ k₁ k₂ k₃ hk₃ h₃₂ h₂₁ hBound hGcd h₁ h₂ h₃ hDeep
  have hn : 0 < n := by
    by_cases hzero : n = 0
    · have hk₁ : k₁ ≤ 1 := by simpa [hzero] using hBound
      omega
    · exact Nat.pos_of_ne_zero hzero
  change edTripleIsDeep n g₁ g₂ g₃ k₁ k₂ k₃ at hDeep
  have hValid : edTripleAdmissible n g₁ g₂ g₃ k₁ k₂ k₃ :=
    ⟨hn, hk₃, h₃₂, h₂₁, hGcd, h₁, h₂, h₃, hDeep⟩
  change (k₁, k₂, k₃) ∈ (edTripleInfinite ++ edTripleSporadic)
  exact h.1 n g₁ g₂ g₃ k₁ k₂ k₃ hValid
