import Mathlib
import Target

open Filter
open scoped Topology

private def Erdos261.a : ℕ → ℕ
  | 0 => 3
  | 1 => 6
  | 2 => 8
  | n + 3 => n + 15

private def Erdos261.b : ℕ → ℕ
  | 0 => 4
  | 1 => 5
  | 2 => 6
  | n + 3 => n + 15

private theorem Erdos261.real_tail :
    HasSum (fun n : ℕ => ((n : ℝ) + 15) / 2 ^ (n + 15)) ((1 : ℝ) / 1024) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ => by positivity)]
  let f : ℕ → ℝ := fun n => ((n : ℝ) + 16) * (1 / 2 : ℝ)^n / 16384
  have hn := tendsto_self_mul_const_pow_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have ht : Tendsto f atTop (𝓝 0) := by
    have h := (hn.add (hp.const_mul (16 : ℝ))).div_const (16384 : ℝ)
    simpa [f, add_mul] using h
  have hstep (n : ℕ) :
      ((n : ℝ) + 15) / 2 ^ (n + 15) = f n - f (n+1) := by
    simp only [f, pow_add, Nat.cast_add, Nat.cast_one]
    norm_num
    simp only [one_div, inv_pow]
    field_simp
    ring
  have h0 : f 0 = (1 : ℝ) / 1024 := by norm_num [f]
  have hs (n : ℕ) :
      (∑ i ∈ Finset.range n, ((i : ℝ) + 15) / 2 ^ (i + 15)) = (1 : ℝ) / 1024 - f n := by
    calc
      _ = ∑ i ∈ Finset.range n, -(f (i + 1) - f i) := by
        simp only [hstep, neg_sub]
      _ = _ := by rw [Finset.sum_neg_distrib, Finset.sum_range_sub, h0]; ring
  simp_rw [hs]
  simpa using (tendsto_const_nhds.sub ht :
    Tendsto (fun n => (1 : ℝ) / 1024 - f n) atTop (𝓝 ((1 : ℝ) / 1024 - 0)))

private theorem Erdos261.rat_tail :
    HasSum (fun n : ℕ => ((n + 15 : ℕ) : ℚ) / 2 ^ (n + 15)) ((1 : ℚ) / 1024) := by
  have hr := Erdos261.real_tail
  unfold HasSum at hr ⊢
  apply Rat.isEmbedding_coe_real.tendsto_nhds_iff.mpr
  simp only [Function.comp_def]
  push_cast
  exact hr

private theorem Erdos261.sum_a :
    HasSum (fun n => (Erdos261.a n : ℚ) / 2 ^ Erdos261.a n) (513 / 1024 : ℚ) := by
  have h := (hasSum_nat_add_iff (f := fun n => (Erdos261.a n : ℚ) / 2 ^ Erdos261.a n) 3).mp
    Erdos261.rat_tail
  norm_num [Finset.sum_range_succ, Erdos261.a] at h ⊢
  exact h

private theorem Erdos261.sum_b :
    HasSum (fun n => (Erdos261.b n : ℚ) / 2 ^ Erdos261.b n) (513 / 1024 : ℚ) := by
  have h := (hasSum_nat_add_iff (f := fun n => (Erdos261.b n : ℚ) / 2 ^ Erdos261.b n) 3).mp
    Erdos261.rat_tail
  norm_num [Finset.sum_range_succ, Erdos261.b] at h ⊢
  exact h

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨513 / 1024, Cardinal.two_le_iff.mpr ?_⟩
  have ha : erdos261InfiniteRepresentation (513 / 1024) Erdos261.a := by
    refine ⟨strictMono_nat_of_lt_succ (fun n => ?_), (fun n => ?_), Erdos261.sum_a.summable,
      Erdos261.sum_a.tsum_eq.symm⟩
    · rcases n with _ | _ | _ | n <;> simp [Erdos261.a]
    · rcases n with _ | _ | _ | n <;> simp [Erdos261.a]
  have hb : erdos261InfiniteRepresentation (513 / 1024) Erdos261.b := by
    refine ⟨strictMono_nat_of_lt_succ (fun n => ?_), (fun n => ?_), Erdos261.sum_b.summable,
      Erdos261.sum_b.tsum_eq.symm⟩
    · rcases n with _ | _ | _ | n <;> simp [Erdos261.b]
    · rcases n with _ | _ | _ | n <;> simp [Erdos261.b]
  refine ⟨⟨Erdos261.a, ha⟩, ⟨Erdos261.b, hb⟩, ?_⟩
  intro he
  have h : Erdos261.a 0 = Erdos261.b 0 := congrArg (fun x : {a : ℕ → ℕ // erdos261InfiniteRepresentation (513 / 1024) a} => x.val 0) he
  norm_num [Erdos261.a, Erdos261.b] at h
