import Target
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

private lemma val_add_mod_two {m : ℕ} [NeZero m] (hm : 2 ∣ m) (a b : ZMod m) :
    (a+b).val % 2 = (a.val+b.val) % 2 := by
  rw [ZMod.val_add, Nat.mod_mod_of_dvd _ hm]

private theorem four_translates_meet {G : Type*} [AddGroup G] [DecidableEq G]
    (O B : Finset G) (hB : B ⊆ O)
    (r s t : G)
    (hr : ∀ x ∈ O, x+r ∈ O)
    (hs : ∀ x ∈ O, x+s ∈ O)
    (ht : ∀ x ∈ O, x+t ∈ O)
    (hDense : 3*O.card < 4*B.card) :
    ∃ x ∈ B, x+r ∈ B ∧ x+s ∈ B ∧ x+t ∈ B := by
  let bad := O \ B
  let hits (a : G) := bad.image (fun y => y-a)
  let combined := bad ∪ hits r ∪ hits s ∪ hits t
  have card_hits (a : G) : (hits a).card = bad.card :=
    Finset.card_image_of_injective bad (fun _ _ h => sub_left_inj.mp h)
  have hb : bad.card + B.card = O.card := Finset.card_sdiff_add_card_eq_card hB
  have hUnion : combined.card ≤ 4*bad.card := by
    have h1 := Finset.card_union_le bad (hits r)
    have h2 := Finset.card_union_le (bad ∪ hits r) (hits s)
    have h3 := Finset.card_union_le (bad ∪ hits r ∪ hits s) (hits t)
    rw [card_hits r] at h1
    rw [card_hits s] at h2
    rw [card_hits t] at h3
    dsimp [combined]
    omega
  obtain ⟨x,hx,hxOutside⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show combined.card < O.card by omega)
  simp only [combined, Finset.mem_union, not_or] at hxOutside
  have hxB : x ∈ B := by
    by_contra h
    exact hxOutside.1.1.1 (Finset.mem_sdiff.mpr ⟨hx,h⟩)
  have lift (a : G) (ha : x+a ∈ O) (hOutside : x ∉ hits a) : x+a ∈ B := by
    by_contra h
    apply hOutside
    exact Finset.mem_image.mpr ⟨x+a, Finset.mem_sdiff.mpr ⟨ha,h⟩, add_sub_cancel_right x a⟩
  exact ⟨x,hxB,lift r (hr x hx) hxOutside.1.1.2,
    lift s (hs x hx) hxOutside.1.2, lift t (ht x hx) hxOutside.2⟩

theorem wishpool_solution : wishpool_target_prop := by
  intro m _ hm4 _ A hFree hDense
  dsimp only
  intro a ha b hb hab
  have hm2 : 2 ∣ m := dvd_trans (by decide : 2 ∣ 4) hm4
  have hmPos : 1 < m := Nat.lt_of_lt_of_le (by decide : 1 < 4)
    (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne m)) hm4)
  have _ : Fact (1 < m) := ⟨hmPos⟩
  let O := Finset.univ.filter (fun z : ZMod m => z.val % 2 = 1)
  let E := Finset.univ.filter (fun z : ZMod m => z.val % 2 ≠ 1)
  let B := A.filter (fun z : ZMod m => z.val % 2 = 1)
  have hPart : O.card+E.card=m := by
    simpa [O,E] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (ZMod m))) (p := fun z => z.val % 2 = 1)
  have hInto : O.image (fun z => z+1) ⊆ E := by
    intro u hu
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hu
    have hp : z.val % 2 = 1 := (Finset.mem_filter.mp hz).2
    simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [val_add_mod_two hm2, ZMod.val_one m]
    omega
  have hOCard : 2*O.card ≤ m := by
    have h := Finset.card_le_card hInto
    rw [Finset.card_image_of_injective O (fun _ _ h => add_right_cancel h)] at h
    omega
  have hBO : B ⊆ O := by
    intro z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩
  have haEven := (Finset.mem_filter.mp ha).2
  have hbEven := (Finset.mem_filter.mp hb).2
  have habEven := (Finset.mem_filter.mp hab).2
  have reflect {t : ZMod m} (he : t.val%2=0) (z : ZMod m) (hz : z ∈ O) : z+t ∈ O := by
    have hz' := (Finset.mem_filter.mp hz).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [val_add_mod_two hm2]
    omega
  have hBlarge : 3*O.card < 4*B.card := by
    change 3*m < 8*B.card at hDense
    omega
  obtain ⟨z,hz,hza,hzb,hzab⟩ := four_translates_meet O B hBO a b (a+b)
    (reflect haEven) (reflect hbEven) (reflect habEven) hBlarge
  apply hFree
  refine ⟨z,a,b,(Finset.mem_filter.mp hz).1,(Finset.mem_filter.mp ha).1,
      (Finset.mem_filter.mp hb).1,(Finset.mem_filter.mp hza).1,(Finset.mem_filter.mp hzb).1,
      (Finset.mem_filter.mp hab).1,?_⟩
  simpa [add_assoc] using (Finset.mem_filter.mp hzab).1
