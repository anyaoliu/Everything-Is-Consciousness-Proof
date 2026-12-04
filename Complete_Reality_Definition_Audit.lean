/-
Original theory and core argument: Anyao Liu (刘安尧)
-/

import Lean

/- Main book pp. 162, 169–173; appendix C1/C2 and QSL.
   Distinguish "there is an actual episode" from the book's
   notion of a complete account of the SAME actual reality.
   No axiom postulates that the ground is conscious. -/
namespace ExperienceCriteria
structure Reality (E Q R : Type) where
  occurs : E → Prop
  feltAs : E → Q
  actualRoot : R → Prop
  responsibility : R → R → Prop

-- A record can be a name/report, which need not recreate a qualitative
-- account, or it can record both the actual episode and its felt character.
structure Ledger (E Q R : Type) where
  includes : R → Prop
  record : E → Option Q

variable {E Q R : Type}

def RetainsOccurrence (l : Ledger E Q R) (e : E) : Prop :=
  ∃ q, l.record e = some q

def RetainsSpecificity (v : Reality E Q R) (l : Ledger E Q R) (e : E) : Prop :=
  l.record e = some (v.feltAs e)

def CompleteForSameReality (v : Reality E Q R) (l : Ledger E Q R) : Prop :=
  (∀ e, v.occurs e → RetainsSpecificity v l e) ∧
  (∀ r, v.actualRoot r → l.includes r) ∧
  (∀ r h, l.includes r → v.responsibility h r → l.includes h)

-- Pure witnessed semantics, not arbitrary flags set on all roots.
def ThreeCriteria (v : Reality E Q R) (l : Ledger E Q R) : Prop :=
  (∃ e, v.occurs e) ∧
  (∃ e, v.occurs e ∧ RetainsOccurrence l e) ∧
  (∃ e, v.occurs e ∧ RetainsSpecificity v l e)

theorem removalLosesSameReality (v : Reality E Q R) (l : Ledger E Q R)
    (e : E) (h : v.occurs e) (lost : ¬ RetainsSpecificity v l e) :
    ¬ CompleteForSameReality v l :=
  fun full => lost (full.1 e h)

theorem sameWitnessPaysThree (v : Reality E Q R) (l : Ledger E Q R)
    (actual : ∃ e, v.occurs e) (complete : CompleteForSameReality v l) :
    ∃ e, v.occurs e ∧ RetainsOccurrence l e ∧ RetainsSpecificity v l e := by
  obtain ⟨e, he⟩ := actual
  have hq := complete.1 e he
  exact ⟨e, he, ⟨v.feltAs e, hq⟩, hq⟩

theorem criteriaDerived (v : Reality E Q R) (l : Ledger E Q R)
    (actual : ∃ e, v.occurs e) (complete : CompleteForSameReality v l) :
    ThreeCriteria v l := by
  obtain ⟨e, he, ho, hq⟩ := sameWitnessPaysThree v l actual complete
  exact ⟨actual, ⟨e, he, ho⟩, ⟨e, he, hq⟩⟩

def OutsideMaker (v : Reality E Q R) (l : Ledger E Q R) (r : R) : Prop :=
  ∃ h, v.responsibility h r ∧ ¬ l.includes h

theorem outsideMakerCannotPass (v : Reality E Q R) (l : Ledger E Q R)
    (complete : CompleteForSameReality v l) (r : R) (actual : v.actualRoot r) :
    ¬ OutsideMaker v l r := by
  rintro ⟨h, pays, outside⟩
  exact outside (complete.2.2 r h (complete.2.1 r actual) pays)

-- Joint result for every account that is complete, without taking any
-- of the recovered criteria as independent premises.
theorem fromExperienceToScope (v : Reality E Q R)
    (actual : ∃ e, v.occurs e) :
    ∀ l, CompleteForSameReality v l →
      ThreeCriteria v l ∧ ∀ r, v.actualRoot r → ¬ OutsideMaker v l r :=
  fun l full => ⟨criteriaDerived v l actual full, outsideMakerCannotPass v l full⟩

-- Distinguish the native result from interpreting the intrinsically
-- typed conclusion in a richer vocabulary. This is the remaining step.
theorem intrinsicConclusionWithReading (v : Reality E Q R) (l : Ledger E Q R)
    (actual : ∃ e, v.occurs e) (full : CompleteForSameReality v l)
    (Internal Alien : R → Prop)
    (internalReading : ∀ r, v.actualRoot r → ThreeCriteria v l →
      ¬ OutsideMaker v l r → Internal r)
    (alienReading : ∀ r, v.actualRoot r → Alien r → OutsideMaker v l r) :
    ∀ r, v.actualRoot r → Internal r ∧ ¬ Alien r := by
  obtain ⟨criteria, noOutside⟩ := fromExperienceToScope v actual l full
  intro r hr
  exact ⟨internalReading r hr criteria (noOutside r hr),
    fun alien => noOutside r hr (alienReading r hr alien)⟩

end ExperienceCriteria
#print axioms ExperienceCriteria.removalLosesSameReality
#print axioms ExperienceCriteria.sameWitnessPaysThree
#print axioms ExperienceCriteria.criteriaDerived
#print axioms ExperienceCriteria.outsideMakerCannotPass
#print axioms ExperienceCriteria.fromExperienceToScope
#print axioms ExperienceCriteria.intrinsicConclusionWithReading

/- Verification of the operational completeness definition used in
   Experience_To_Criteria_Proof, based on main text p.169 and appendix p.75.
   This concerns the same stipulated Reality and its ledger, not uniqueness
   of the word 'complete' or a claim that humans have found all grounds. -/
namespace ExperienceCriteria.Completeness
variable {E Q R : Type}

def LostExperience (v : Reality E Q R) (l : Ledger E Q R) : Prop :=
  ∃ e, v.occurs e ∧ ¬ RetainsSpecificity v l e

def LostRoot (v : Reality E Q R) (l : Ledger E Q R) : Prop :=
  ∃ r, v.actualRoot r ∧ ¬ l.includes r

def LostBasis (v : Reality E Q R) (l : Ledger E Q R) : Prop :=
  ∃ r h, l.includes r ∧ v.responsibility h r ∧ ¬ l.includes h

theorem completeIffNoOmission (v : Reality E Q R) (l : Ledger E Q R) :
    CompleteForSameReality v l ↔ ¬ (LostExperience v l ∨ LostRoot v l ∨ LostBasis v l) := by
  classical
  constructor
  · intro full lost
    rcases lost with ⟨e, he, hm⟩ | ⟨r, hr, hm⟩ | ⟨r, h, hr, pays, hm⟩
    · exact hm (full.1 e he)
    · exact hm (full.2.1 r hr)
    · exact hm (full.2.2 r h hr pays)
  · intro no
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      exact Classical.byContradiction (fun missing => no (Or.inl ⟨e,he,missing⟩))
    · intro r hr
      exact Classical.byContradiction (fun missing => no (Or.inr (Or.inl ⟨r,hr,missing⟩)))
    · intro r h hr pay
      exact Classical.byContradiction (fun missing =>
        no (Or.inr (Or.inr ⟨r,h,hr,pay,missing⟩)))

-- Exact data, not a claim that real investigators possess such data.
def faithfulLedger (v : Reality E Q R) : Ledger E Q R :=
  ⟨fun _ => True, fun e => some (v.feltAs e)⟩

theorem satisfiableForAnyStipulatedReality (v : Reality E Q R) :
    ∃ l, CompleteForSameReality v l :=
  ⟨faithfulLedger v, (fun _ _ => rfl), (fun _ _ => True.intro),
    (fun _ _ _ _ => True.intro)⟩

def concrete : Reality Unit Bool Bool where
  occurs := fun _ => True
  feltAs := fun _ => true
  actualRoot := fun r => r = true
  responsibility := fun h r => h = false ∧ r = true

-- Records that an episode happened, but assigns the wrong quality.
def badFeel : Ledger Unit Bool Bool := ⟨fun _ => True, fun _ => some false⟩

theorem wrongQualityAloneBreaksComplete :
    RetainsOccurrence badFeel () ∧
    LostExperience concrete badFeel ∧ ¬ LostRoot concrete badFeel ∧ ¬ LostBasis concrete badFeel ∧
    ¬ CompleteForSameReality concrete badFeel := by
  have lost : LostExperience concrete badFeel := by
    refine ⟨(),True.intro,?_⟩
    intro h; cases h
  exact ⟨⟨false,rfl⟩, lost,
    (fun ⟨_, _, no⟩ => no True.intro),
    (fun ⟨_, _, _, _, no⟩ => no True.intro),
    (fun yes => (completeIffNoOmission _ _).mp yes (Or.inl lost))⟩

def badRoot : Ledger Unit Bool Bool := ⟨fun _ => False, fun _ => some true⟩

theorem missingRootAloneBreaksComplete :
    ¬ LostExperience concrete badRoot ∧ LostRoot concrete badRoot ∧
    ¬ LostBasis concrete badRoot ∧ ¬ CompleteForSameReality concrete badRoot := by
  have lost : LostRoot concrete badRoot := ⟨true,rfl,fun h => h⟩
  exact ⟨(fun ⟨_, _, no⟩ => no rfl), lost, (fun ⟨_, _, no, _, _⟩ => no),
    (fun yes => (completeIffNoOmission _ _).mp yes (Or.inr (Or.inl lost)))⟩

def badBasis : Ledger Unit Bool Bool := ⟨fun x => x = true, fun _ => some true⟩

theorem missingBasisAloneBreaksComplete :
    ¬ LostExperience concrete badBasis ∧ ¬ LostRoot concrete badBasis ∧
    LostBasis concrete badBasis ∧ ¬ CompleteForSameReality concrete badBasis := by
  have lost : LostBasis concrete badBasis := by
    refine ⟨true,false,rfl,⟨rfl,rfl⟩,?_⟩
    intro h; cases h
  exact ⟨(fun ⟨_, _, no⟩ => no rfl), (fun ⟨_, yes, no⟩ => no yes), lost,
    (fun yes => (completeIffNoOmission _ _).mp yes (Or.inr (Or.inr lost)))⟩

theorem nonVacuousConcrete :
    (∃ e, concrete.occurs e) ∧ (∃ r, concrete.actualRoot r) ∧
    (∃ h r, h ≠ r ∧ concrete.responsibility h r) ∧
    CompleteForSameReality concrete (faithfulLedger concrete) := by
  exact ⟨⟨(),True.intro⟩, ⟨true,rfl⟩, ⟨false,true,by decide,⟨rfl,rfl⟩⟩,
    ⟨(fun _ _ => rfl), (fun _ _ => True.intro), (fun _ _ _ _ => True.intro)⟩⟩

end ExperienceCriteria.Completeness
#print axioms ExperienceCriteria.Completeness.completeIffNoOmission
#print axioms ExperienceCriteria.Completeness.satisfiableForAnyStipulatedReality
#print axioms ExperienceCriteria.Completeness.wrongQualityAloneBreaksComplete
#print axioms ExperienceCriteria.Completeness.missingRootAloneBreaksComplete
#print axioms ExperienceCriteria.Completeness.missingBasisAloneBreaksComplete
#print axioms ExperienceCriteria.Completeness.nonVacuousConcrete
