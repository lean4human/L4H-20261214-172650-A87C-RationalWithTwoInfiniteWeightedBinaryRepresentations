import Target

open scoped BigOperators

private def e261Weight (n : ℕ) : ℚ :=
  (n : ℚ) / (2 : ℚ) ^ n

-- Zeraoulia Rafik's witnesses, Erdős Problems forum, 27 April 2026.
private def e261OmitFour (n : ℕ) : ℕ :=
  if n < 3 then n + 1 else n + 2

private def e261OmitFiveSix (n : ℕ) : ℕ :=
  if n < 4 then n + 1 else n + 3

private theorem e261HasSumAll : HasSum e261Weight 2 := by
  have hratio : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num [Real.norm_eq_abs]
  have hgeo := hasSum_coe_mul_geometric_of_norm_lt_one hratio
  have hvalue : (1 / 2 : ℝ) / (1 - 1 / 2) ^ 2 = 2 := by norm_num
  rw [hvalue] at hgeo
  have hreal : HasSum (fun n : ℕ => (n : ℝ) / (2 : ℝ) ^ n) (2 : ℝ) := by
    simpa only [one_div, one_mul, inv_pow, div_eq_mul_inv] using hgeo
  refine (Topology.IsInducing.hasSum_iff
    (g := (Rat.castHom ℝ).toAddMonoidHom) Rat.isEmbedding_coe_real.isInducing e261Weight 2).mp ?_
  change HasSum (fun n => (e261Weight n : ℝ)) ((2 : ℚ) : ℝ)
  simpa only [e261Weight, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat] using hreal

private theorem e261HasSumTail :
    HasSum (fun n : ℕ => e261Weight (n + 7)) (1 / 8 : ℚ) := by
  have htail := (hasSum_nat_add_iff' (f := e261Weight) 7).mpr e261HasSumAll
  convert htail using 1 <;> norm_num [e261Weight, Finset.sum_range_succ]

private theorem e261HasSumOmitFour :
    HasSum (fun n => e261Weight (e261OmitFour n)) (7 / 4 : ℚ) := by
  apply (hasSum_nat_add_iff' (f := fun n => e261Weight (e261OmitFour n)) 5).mp
  have hindex (n : ℕ) : e261OmitFour (n + 5) = n + 7 := by
    simp [e261OmitFour, show ¬ n + 5 < 3 by omega, Nat.add_assoc]
  simp_rw [hindex]
  convert e261HasSumTail using 1 <;> norm_num [e261Weight, e261OmitFour, Finset.sum_range_succ]

private theorem e261HasSumOmitFiveSix :
    HasSum (fun n => e261Weight (e261OmitFiveSix n)) (7 / 4 : ℚ) := by
  apply (hasSum_nat_add_iff' (f := fun n => e261Weight (e261OmitFiveSix n)) 4).mp
  have hindex (n : ℕ) : e261OmitFiveSix (n + 4) = n + 7 := by
    simp [e261OmitFiveSix, show ¬ n + 4 < 4 by omega, Nat.add_assoc]
  simp_rw [hindex]
  convert e261HasSumTail using 1 <;> norm_num [e261Weight, e261OmitFiveSix, Finset.sum_range_succ]

private theorem e261Representation {x : ℚ} {a : ℕ → ℕ}
    (ha : StrictMono a) (hfirst : 1 ≤ a 0) (hsum : HasSum (fun n => e261Weight (a n)) x) :
    erdos261InfiniteRepresentation x a :=
  ⟨ha, fun n => hfirst.trans (ha.monotone (Nat.zero_le n)), hsum.summable,
    hsum.tsum_eq.symm⟩

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  refine ⟨(7 / 4 : ℚ), Cardinal.two_le_iff.mpr ?_⟩
  have hFour : erdos261InfiniteRepresentation (7 / 4) e261OmitFour := by
    refine e261Representation (strictMono_nat_of_lt_succ fun n => ?_) (by decide) e261HasSumOmitFour
    simp only [e261OmitFour]
    split_ifs <;> omega
  have hFiveSix : erdos261InfiniteRepresentation (7 / 4) e261OmitFiveSix := by
    refine e261Representation (strictMono_nat_of_lt_succ fun n => ?_) (by decide) e261HasSumOmitFiveSix
    simp only [e261OmitFiveSix]
    split_ifs <;> omega
  refine ⟨⟨e261OmitFour, hFour⟩, ⟨e261OmitFiveSix, hFiveSix⟩, ?_⟩
  intro heq
  have hAtThree := congrArg
    (fun a : {a : ℕ → ℕ // erdos261InfiniteRepresentation (7 / 4) a} => a.val 3) heq
  change e261OmitFour 3 = e261OmitFiveSix 3 at hAtThree
  norm_num [e261OmitFour, e261OmitFiveSix] at hAtThree
