import OMAReductions.R_oeis_a238506_R1

/-!
# Finite witnesses for A238506

The first hypothesis concerns the indices having certificates in the accompanying
proof. The second specifies one primorial candidate at each remaining index.
An entry lists the index, the splitting index, and the zero-based case in the
source's order. The index bounds and coverage of 2 through 100 are verified below.

Credit: @Rhonsua
-/

namespace OMA.R_oeis_a238506_R1_H1_R1

open OMA.S_oeis_a238506

private theorem count_pos_of_case {n i tag : ℕ}
    (hi : 2 ≤ i) (hin : i ≤ n) (htag : tag < 4) (hp : ((cases n i)[tag]!).natAbs.Prime) :
    0 < a n := by
  have hlen : tag < (cases n i).length := by simpa only [cases, List.length_cons, List.length_nil] using htag
  have hmem : (cases n i)[tag]! ∈ cases n i := by
    rw [getElem!_pos (cases n i) tag hlen]
    exact List.getElem_mem hlen
  have hfilter : (cases n i)[tag]! ∈ (cases n i).filter (fun v => decide v.natAbs.Prime) :=
    List.mem_filter.mpr ⟨hmem, decide_eq_true hp⟩
  exact lt_of_lt_of_le (List.length_pos_of_mem hfilter) (Finset.single_le_sum
    (f := fun j => ((cases n j).filter fun v => decide v.natAbs.Prime).length)
    (fun _ _ => Nat.zero_le _) (Finset.mem_Icc.mpr ⟨hi, hin⟩))

private theorem combine (rows : List (ℕ × ℕ × ℕ)) (hfirst : ∀ n : ℕ, ((2 ≤ n ∧ n ≤ 56) ∨ n = 58 ∨ n = 59 ∨ n = 61 ∨ n = 65 ∨ n = 69 ∨ n = 75 ∨ n = 84) → 0 < a n)
    (hpr : ∀ w ∈ rows, ((cases w.1 w.2.1)[w.2.2]!).natAbs.Prime)
    (hb : rows.all (fun w => decide (2 ≤ w.2.1 ∧ w.2.1 ≤ w.1 ∧ w.2.2 < 4)) = true)
    (hc : ∀ n : Fin 101, 2 ≤ n.val →
      ((2 ≤ n.val ∧ n.val ≤ 56) ∨ n.val = 58 ∨ n.val = 59 ∨ n.val = 61 ∨
        n.val = 65 ∨ n.val = 69 ∨ n.val = 75 ∨ n.val = 84) ∨ n.val ∈ rows.map Prod.fst) :
    OMA.R_oeis_a238506_R1.H1 := by
  intro n hn hmax
  rcases hc ⟨n, by omega⟩ hn with h | h
  · exact hfirst n h
  · obtain ⟨w, hw, he⟩ := List.mem_map.mp h
    have hbounds := List.all_eq_true.mp hb w hw
    simp only [decide_eq_true_eq] at hbounds
    change w.1 = n at he
    rw [← he]
    exact count_pos_of_case hbounds.1 hbounds.2.1 hbounds.2.2 (hpr w hw)

/-- Positivity at each of the 62 indices certified by the first step. -/
def H1 : Prop :=
  ∀ n : ℕ, ((2 ≤ n ∧ n ≤ 56) ∨ n = 58 ∨ n = 59 ∨ n = 61 ∨ n = 65 ∨ n = 69 ∨
    n = 75 ∨ n = 84) → 0 < a n

/-- Primality of one specified candidate for each of the 37 remaining indices. -/
def H2 : Prop :=
  ∀ w ∈ ([(57,35,2), (60,35,0), (62,39,0), (63,36,1), (64,35,0), (66,41,2),
           (67,38,3), (68,44,3), (70,41,1), (71,42,1), (72,39,1), (73,40,0),
           (74,42,3), (76,43,2), (77,41,0), (78,46,3), (79,50,3), (80,49,1),
           (81,54,2), (82,50,3), (83,51,2), (85,50,1), (86,50,3), (87,50,1),
           (88,54,3), (89,50,2), (90,53,2), (91,50,0), (92,51,3), (93,56,1),
           (94,55,2), (95,58,1), (96,56,3), (97,55,1), (98,41,1), (99,60,0),
           (100,69,2)] : List (ℕ × ℕ × ℕ)),
    ((cases w.1 w.2.1)[w.2.2]!).natAbs.Prime

theorem main : H1 → H2 → OMA.R_oeis_a238506_R1.H1 := by
  intro hfirst hrest
  unfold H2 at hrest
  apply combine _ hfirst hrest <;> decide +kernel

end OMA.R_oeis_a238506_R1_H1_R1
