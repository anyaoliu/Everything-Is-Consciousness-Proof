/-
Original theory and core argument: Anyao Liu (刘安尧)
-/

import Lean

/-!
# Complete Lean proof and audit

Standalone Lean 4.19.0 source for the formally scoped arguments in *A Dream That Never Happened and Continues to Burn*. It combines the original audit, the completeness proof, and C17A's consciousness and true void proof.

Verify the whole file with `lean Dream_Complete_Audit_EN.lean`.

## An unconditional proof of “everything is consciousness” as a claim about constitutive belonging

The sole empirical starting point is that at least one experience actually occurs. “Unconditional”
means that the proof requires no further empirical fact and does not assume that any actual root
already belongs to consciousness. `ExperienceCriteria.Direct.fromExperienceDirect` proves that
ontic belonging, in the constitutive sense used here, cannot be assigned arbitrarily.

Fix any reality `v`. A complete
account of it preserves how each actual episode feels, includes every actual root, and includes every
constitutive basis of each entry. For example, if an episode is painful, an account that records it
as an itch loses a fact about that reality even if it correctly records that an experience occurred.

The book expresses “everything is consciousness” in terms of constitutive belonging. For every complete
account of that reality, `ExperienceCriteria.sameWitnessPaysThree` shows that one episode witnesses
all three criteria. It occurred, the account retains its occurrence, and the account preserves how it felt.
`ExperienceCriteria.Direct.fromExperienceDirect` further proves that for every actual root, every basis
reached by following its constitutive relations belongs to this same account that meets the experiential
criteria. These properties give the formal criterion of internality. Classifying that same root
as strictly alien would require a basis on its constitutive path that lies outside the complete
account. `ExperienceCriteria.Direct.directC2` rules out such a witness, so the opposite classification
is impossible under the same reading. Whether a particular root currently feels anything is a separate question.

Completeness enters in the quantifier
over complete accounts. `ExperienceCriteria.Completeness.satisfiableForAnyStipulatedReality` also
constructs such an account for each given reality. If another theory uses different predicates for
internality or alien kind, `ExperienceCriteria.intrinsicConclusionWithReading` states the semantic
connections needed to transfer the result.

The unconditional result stated here concerns constitutive belonging. Later theorems state their own
parameters and premises. For example, the true-void theorem
`ConsciousnessTrueVoid.FromExperience.cgtvFromExperience` also quantifies over a presentation of terminal-role criteria.
`SICIRefutation.excludesFamily` rules out every interpretation that entails the negation of the core
claim under the same reading. For compatibility with a complete
account, see `SICIRefutation.refutedIffObstruction` and `SICIRefutation.arbitraryClaimRefutedIff`.
-/


/-! ## CoreAudit_Lean419.lean -/


/-
  Core audit of A Dream That Never Happened and Continues to Burn
  Source: 2026-09-22 appendix, R5, R8, C1-C2, C17A, 98A,
  MPSG / UCSRT, AMWAN / DRACS / MACS / CW-LAMWAN.
  This section separates the argument into interface theorems. Each signature states the local
  premises used to pass between its predicates. The later direct proof, fromExperienceDirect,
  defines belonging through experiential criteria and constitutive paths. Its own signature gives its inputs.
  This section was checked in Lean 4.19.0 and introduces no global axioms or proof placeholders.
  Lean Prop is the metalanguage, not the object's FDE truth value.
-/
namespace DreamAudit

universe u v w z

section Ontology
variable {Root : Type u} {Ground : Type v} {Quale : Type w}

-- BCSR: semantic qualification is not the definition of the entire domain.
theorem bcsr (g : Ground) (ActualExperience : Quale → Prop)
    (CompleteReality APTR ConsciousGround : Ground → Prop)
    (SemanticSourceCert Criterion : Prop)
    (q : Quale) (hq : ActualExperience q) (hg : CompleteReality g)
    (semantic : SemanticSourceCert) (criterion : Criterion)
    (aptr : ActualExperience q → CompleteReality g → APTR g)
    (bridge : SemanticSourceCert → APTR g → Criterion → ConsciousGround g) :
    ConsciousGround g :=
  bridge semantic (aptr hq hg) criterion

-- C1: RealityQualification, CGRC, intrinsic responsibility and ORC.
theorem sici1a (g : Ground)
    (ActualRoot RQ Internal : Root → Prop)
    (Registered : Root → Ground → Prop)
    (Truthmaker : Root → Root → Prop)
    (Complete ConsciousGround : Ground → Prop)
    (hg : Complete g) (cg : ConsciousGround g)
    (rootRQ : ∀ r, ActualRoot r → RQ r)
    (cgrc : ∀ r, RQ r → Complete g → Registered r g)
    (wcrc : ∀ r h, ActualRoot r → Truthmaker h r → Registered h g)
    (orc : ∀ r, Registered r g →
      (∀ h, Truthmaker h r → Registered h g) → ConsciousGround g → Internal r) :
    ∀ r, ActualRoot r → Internal r := by
  intro r hr
  exact orc r (cgrc r (rootRQ r hr) hg) (fun h ht => wcrc r h hr ht) cg

-- C2: explicitly reconstruct the alien-kind exclusion-certificate requirement.
-- This is a substantive interface, NOT a consequence of set membership alone.
theorem sici1b (g : Ground) (ActualRoot Alien : Root → Prop)
    (Registered : Root → Ground → Prop) (Truthmaker : Root → Root → Prop)
    (wcrc : ∀ r h, ActualRoot r → Truthmaker h r → Registered h g)
    (alienCertificate : ∀ r, Alien r → ∃ h, Truthmaker h r ∧ ¬ Registered h g) :
    ∀ r, ActualRoot r → ¬ Alien r := by
  intro r hr ha
  obtain ⟨h, ht, hn⟩ := alienCertificate r ha
  exact hn (wcrc r h hr ht)

theorem noIndependentAlien (ActualRoot Internal Alien : Root → Prop)
    (a : ∀ r, ActualRoot r → Internal r)
    (b : ∀ r, ActualRoot r → ¬ Alien r) :
    ¬ ∃ r, ActualRoot r ∧ (¬ Internal r ∨ Alien r) := by
  intro hx
  obtain ⟨r, hr, h⟩ := hx
  cases h with
  | inl hn => exact hn (a r hr)
  | inr ha => exact b r hr ha

-- SICI-2 is deliberately NOT inferred: one silent support is consistent
-- with the two SICI conclusions in this reduced predicate model.
example : ∃ ActualRoot Internal Alien Feels : Unit → Prop,
    (∀ r, ActualRoot r → Internal r) ∧
    (∀ r, ActualRoot r → ¬ Alien r) ∧
    (∃ r, ActualRoot r ∧ ¬ Feels r) := by
  exact ⟨fun _ => True, fun _ => True, fun _ => False, fun _ => False,
    (fun _ _ => True.intro), (fun _ _ h => h), ⟨(), True.intro, fun h => h⟩⟩
end Ontology

section Shadow
variable {X : Type u} {Axis : Type v}

def Top (qualified : X → Axis → X → Prop) (ge : Axis → X → X → Prop)
    (x : X) (p : Axis) (y : X) : Prop :=
  qualified x p y ∧ ∀ z, qualified x p z → ge p y z

def ValidAxis (qualified : X → Axis → X → Prop) (ge : Axis → X → X → Prop)
    (Declared Fixed : Axis → Prop) (Typed : X → Axis → Prop)
    (x : X) (p : Axis) : Prop :=
  Declared p ∧ Typed x p ∧ (∃ y, qualified x p y) ∧ Fixed p ∧
  (∀ y z, qualified x p y → qualified x p z → ge p y z ∨ ge p z y) ∧
  (∃ y, Top qualified ge x p y)

-- MPSG: the attainment condition pays for existence of a highest candidate.
-- This specialization models the book's Max/Top policy by a total comparison.
theorem mpsg (qualified : X → Axis → X → Prop) (ge : Axis → X → X → Prop)
    (Declared Fixed : Axis → Prop) (Typed : X → Axis → Prop)
    (Real Nontrivial : X → Prop) (x : X) (p : Axis)
    (_hr : Real x) (_hn : Nontrivial x)
    (h : ValidAxis qualified ge Declared Fixed Typed x p) :
    ∃ y, Top qualified ge x p y :=
  h.2.2.2.2.2

-- UCSRT / RealityShadowActuality: real constitutive difference is required.
theorem realShadow (Real Nontrivial : X → Prop)
    (Structural Constitutive RealConstitutive Operative : X → X → Prop)
    (x : X) (hr : Real x) (hn : Nontrivial x)
    (difference : ∃ s, Structural s x ∧ Constitutive s x)
    (ucsrt : ∀ s, Real x → Nontrivial x → Structural s x → Constitutive s x →
      RealConstitutive s x)
    (a3 : ∀ s, RealConstitutive s x → Operative s x) :
    ∃ s, Operative s x := by
  obtain ⟨s, hs, hc⟩ := difference
  exact ⟨s, a3 s (ucsrt s hr hn hs hc)⟩
end Shadow

section Saturation
variable {Candidate : Type u} {Mode : Type v} {Carrier : Type w}

def StrictZero (Determinate Owner : Candidate → Prop) : Prop :=
  ∀ f, Determinate f → ¬ Owner f

def CountWitness (Holds : Mode → Carrier → Prop) (m : Mode) (n : Nat) : Prop :=
  ∃ f : Fin (n+1) → Carrier,
    (∀ i j, f i = f j → i = j) ∧ (∀ i, Holds m (f i))

def Actual (Holds : Mode → Carrier → Prop) (m : Mode) : Prop :=
  ∃ c, Holds m c

-- Count-applicable projection of RAS. Non-countable modes and impossible-state
-- tokens require their separately declared admissibility / actuality rules.
def RAScount (Registered : Mode → Prop) (Holds : Mode → Carrier → Prop) : Prop :=
  ∀ m, Registered m → ∀ n, CountWitness Holds m n

theorem countImpliesActual (Holds : Mode → Carrier → Prop) (m : Mode)
    (h : CountWitness Holds m 0) : Actual Holds m := by
  obtain ⟨f, _, hf⟩ := h
  exact ⟨f ⟨0, Nat.zero_lt_succ 0⟩, hf ⟨0, Nat.zero_lt_succ 0⟩⟩

-- R5.1 direction A. EWP must yield an actually excluded registered token.
theorem rasToZero (Determinate Owner : Candidate → Prop)
    (Registered : Mode → Prop) (Holds : Mode → Carrier → Prop)
    (ewp : ∀ f, Determinate f → Owner f → ∃ m, Registered m ∧ ¬ Actual Holds m)
    (ras : RAScount Registered Holds) : StrictZero Determinate Owner := by
  intro f hd ho
  obtain ⟨m, hm, hna⟩ := ewp f hd ho
  exact hna (countImpliesActual Holds m (ras m hm 0))

-- R5.1 direction B. The critical reconstructed BoundRealityCondition:
-- a missing finite count in the strict-zero ledger qualifies as a real bound.
-- It is not obtained by logic from StrictZero's definition.
-- A2/A3 and the count semantics then pay separately for witnesses.
theorem zeroToRAS (Determinate Owner : Candidate → Prop)
    (Registered : Mode → Prop) (Holds : Mode → Carrier → Prop)
    (QualifiedBound OperativeCountShadow : Mode → Nat → Prop)
    (brc : ∀ m n, Registered m → StrictZero Determinate Owner →
      ¬ CountWitness Holds m n → QualifiedBound m n)
    (shadow : ∀ m n, QualifiedBound m n → OperativeCountShadow m n)
    (countSemantics : ∀ m n, OperativeCountShadow m n → CountWitness Holds m n)
    (sz : StrictZero Determinate Owner) : RAScount Registered Holds := by
  intro m hm n
  cases Classical.em (CountWitness Holds m n) with
  | inl h => exact h
  | inr h => exact countSemantics m n (shadow m n (brc m n hm sz h))

theorem szRasIff (Determinate Owner : Candidate → Prop)
    (Registered : Mode → Prop) (Holds : Mode → Carrier → Prop)
    (ewp : ∀ f, Determinate f → Owner f → ∃ m, Registered m ∧ ¬ Actual Holds m)
    (QualifiedBound OperativeCountShadow : Mode → Nat → Prop)
    (brc : ∀ m n, Registered m → StrictZero Determinate Owner →
      ¬ CountWitness Holds m n → QualifiedBound m n)
    (shadow : ∀ m n, QualifiedBound m n → OperativeCountShadow m n)
    (countSemantics : ∀ m n, OperativeCountShadow m n → CountWitness Holds m n) :
    StrictZero Determinate Owner ↔ RAScount Registered Holds :=
  ⟨zeroToRAS Determinate Owner Registered Holds QualifiedBound OperativeCountShadow
    brc shadow countSemantics,
   rasToZero Determinate Owner Registered Holds ewp⟩

-- Independent countermodel: a real registered mode has no carrier, despite
-- no candidate having exclusive ultimate ownership. Not a model of all A2-A8.
example : StrictZero (fun (_ : Unit) => True) (fun _ => False) ∧
    ¬ Actual (fun (_ : Unit) (_ : Unit) => False) () := by
  constructor
  · intro _ _ h; exact h
  · intro h; obtain ⟨_, hf⟩ := h; exact hf

-- FDE object-level truth states: metalogical negation is not fdeNeg.
structure FDE where
  pos : Bool
  neg : Bool

def fdeNeg (p : FDE) : FDE := ⟨p.neg, p.pos⟩
def fdeAnd (p q : FDE) : FDE := ⟨p.pos && q.pos, p.neg || q.neg⟩
def fdeOr (p q : FDE) : FDE := ⟨p.pos || q.pos, p.neg && q.neg⟩
def Designated (p : FDE) : Prop := p.pos = true

-- P and object-negation(P) are designated; Q need not be designated.
theorem fdeNonExplosion : ∃ p q : FDE,
    Designated p ∧ Designated (fdeNeg p) ∧ ¬ Designated q := by
  refine ⟨⟨true,true⟩, ⟨false,false⟩, rfl, rfl, ?_⟩
  unfold Designated
  decide
end Saturation

section Worldfold
variable {Content : Type u} {Mode : Type v} {World : Type w} {Grammar : Type z}
variable {Carrier : Type u}

-- Syntax formation and denotation are deliberately separate.
theorem universalPhysicalWorldfold (Manifest : Content → Prop)
    (physicalMode : Content → Mode)
    (ModeExpression WellFormed Addressable Registered : Mode → Prop)
    (Holds : Mode → Carrier → Prop)
    (IndependentPhysical : World → Prop) (localGrammar : World → Grammar)
    (Literal : World → Grammar → Content → Prop)
    (formation : ∀ p, Manifest p → ModeExpression (physicalMode p) ∧
      WellFormed (physicalMode p) ∧ Addressable (physicalMode p))
    (a7 : ∀ m, ModeExpression m → WellFormed m → Addressable m → Registered m)
    (ras : RAScount Registered Holds)
    (denotation : ∀ p, Actual Holds (physicalMode p) →
      ∃ W, IndependentPhysical W ∧ Literal W (localGrammar W) p) :
    ∀ p, Manifest p → ∃ W, IndependentPhysical W ∧ Literal W (localGrammar W) p := by
  intro p hp
  obtain ⟨he, hw, ha⟩ := formation p hp
  have hr := a7 (physicalMode p) he hw ha
  exact denotation p (countImpliesActual Holds (physicalMode p) (ras _ hr 0))
end Worldfold

section LogicAudit
variable {L : Type u} {F : Type v} {D : Type w}

def RQETC (RTC Cert Exclusive RQ : L → F → Prop) (l : L) (f : F) : Prop :=
  RTC l f ∧ Cert l f ∧ Exclusive l f ∧ RQ l f

-- QDL and TDD. All object-logics are abstract parameters; the case split is
-- in Lean's classical metalanguage, not imposed on the object's truth values.
theorem tdd (RTC Cert Exclusive RQ Nontrivial Boundary NoAdequate : L → F → Prop)
    (Difference : D → L → F → Prop)
    (qdl : ∀ l f, RQ l f → Nontrivial l f → ∃ d, Difference d l f)
    (boundary : ∀ l f d, Difference d l f → Boundary l f)
    (trivial : ∀ l f, RQETC RTC Cert Exclusive RQ l f →
      ¬ Nontrivial l f → NoAdequate l f) :
    ∀ l f, RQETC RTC Cert Exclusive RQ l f → Boundary l f ∨ NoAdequate l f := by
  intro l f h
  cases Classical.em (Nontrivial l f) with
  | inl hn =>
    obtain ⟨d, hd⟩ := qdl l f h.2.2.2 hn
    exact Or.inl (boundary l f d hd)
  | inr hn => exact Or.inr (trivial l f h hn)

theorem uclNE (ActualSystem : L → Prop)
    (RTC Cert Exclusive RQ Boundary NoAdequate AFI : L → F → Prop)
    (dilemma : ∀ l f, RQETC RTC Cert Exclusive RQ l f → Boundary l f ∨ NoAdequate l f)
    (noBoundaryImmunity : ∀ l f, Boundary l f → ¬ AFI l f)
    (noEmptyImmunity : ∀ l f, NoAdequate l f → ¬ AFI l f) :
    ∀ l f, ActualSystem l → RQETC RTC Cert Exclusive RQ l f → ¬ AFI l f := by
  intro l f _ h
  cases dilemma l f h with
  | inl hb => exact noBoundaryImmunity l f hb
  | inr hn => exact noEmptyImmunity l f hn

-- CULU: universal over the supplied type of logic systems. It does not prove
-- that every conceivable system in an unrestricted universe has this interface.
theorem culu (ActualSystem Capable Counterexample : L → Prop)
    (RTC Cert Exclusive RQ AFI : L → F → Prop)
    (capableRegistered : ∀ l, Capable l → ActualSystem l)
    (ucl : ∀ l f, ActualSystem l → RQETC RTC Cert Exclusive RQ l f → ¬ AFI l f)
    (counterexampleRequiresClaim : ∀ l, Counterexample l → Capable l) :
    ∀ l, (Capable l → ∀ f, RQETC RTC Cert Exclusive RQ l f → ¬ AFI l f) ∧
      (¬ Capable l → ¬ Counterexample l) := by
  intro l
  constructor
  · intro hc f h; exact ucl l f (capableRegistered l hc) h
  · intro hc hce; exact hc (counterexampleRequiresClaim l hce)
end LogicAudit

section TerminalRoot
variable {R : Type u} {L : Type v} {G : Type w}

-- RTOB and RET use positive distinction, not a forced objectifiable /
-- nonobjectifiable dichotomy. These predicates are the same-role interface.
theorem rtob (CompleteTerminalization : L → R → G → Prop)
    (Positive Objectifiable Named Eligible : R → Prop)
    (positive : ∀ l r g, CompleteTerminalization l r g → Positive r)
    (pdor : ∀ r, Positive r → Objectifiable r)
    (tob : ∀ l r g, CompleteTerminalization l r g → Objectifiable r → Named r)
    (nrf : ∀ r, Named r → Objectifiable r → ¬ Eligible r) :
    ∀ l r g, CompleteTerminalization l r g → ¬ Eligible r := by
  intro l r g h
  have ho := pdor r (positive l r g h)
  exact nrf r (tob l r g h ho) ho

theorem ret (Rival : R → G → Prop) (Positive Objectifiable Eligible : R → Prop)
    (rivalPositive : ∀ r g, Rival r g → Positive r)
    (pdor : ∀ r, Positive r → Objectifiable r)
    (nrfRival : ∀ r g, Rival r g → Objectifiable r → ¬ Eligible r) :
    ∀ g, ¬ ∃ r, Rival r g ∧ Eligible r := by
  intro g h
  obtain ⟨r, hr, he⟩ := h
  exact nrfRival r g hr (pdor r (rivalPositive r g hr)) he

def RootTerminalProfile (NoAlien NoOwner NoFloor Withdraw : Prop) : Prop :=
  NoAlien ∧ NoOwner ∧ NoFloor ∧ Withdraw

def TrueVoidRootMode (NoAlien NoOwner NoFloor Withdraw : Prop) : Prop :=
  (NoAlien ∧ NoOwner ∧ NoFloor) ∧ Withdraw

-- CGTV-RM: role-level equivalence, not equality between substances.
-- Truth of the four components must be proven separately.
theorem cgtvRoleEquiv (a b c d : Prop) :
    RootTerminalProfile a b c d ↔ TrueVoidRootMode a b c d := by
  constructor
  · intro h; exact ⟨⟨h.1, h.2.1, h.2.2.1⟩, h.2.2.2⟩
  · intro h; exact ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩

theorem cgtvEstablished (a b c d : Prop) (ha : a) (hb : b) (hc : c) (hd : d) :
    TrueVoidRootMode a b c d :=
  (cgtvRoleEquiv a b c d).mp ⟨ha,hb,hc,hd⟩

-- IPSC / STLB: two separate certificates; no inference from mere unprovability.
theorem ipsc (Given NonObjectifiable : G → Prop)
    (TerminalCertified Violation Withdraw Boundary : R → G → Prop)
    (g : G) (first : Given g) (nonobj : NonObjectifiable g)
    (stlb : ∀ p, TerminalCertified p g → NonObjectifiable g → Violation p g)
    (burn : ∀ p, Violation p g → Withdraw p g ∧ Boundary p g)
    (incompatible : ∀ p, Withdraw p g → ¬ TerminalCertified p g) :
    Given g ∧ ¬ ∃ p, TerminalCertified p g := by
  refine ⟨first, ?_⟩
  intro h
  obtain ⟨p,hp⟩ := h
  exact incompatible p (burn p (stlb p hp nonobj)).1 hp

-- NeverHappened: certification failure requires an explicit birth bridge.
theorem neverHappened (Form CertifiedBirth UltimateBirth : R → Prop)
    (failure : ∀ r, Form r → ¬ CertifiedBirth r)
    (birthCertificationBridge : ∀ r, UltimateBirth r → CertifiedBirth r) :
    ∀ r, Form r → ¬ UltimateBirth r := by
  intro r hf hb
  exact failure r hf (birthCertificationBridge r hb)
end TerminalRoot

section Affect
variable {A : Type u} {Q : Type v} {R : Type w} {W : Type z}
variable {M : Type u} {Member : Type v}

-- The local premise genesisSource supplies the source witness for each present quality in qualitativeAncestry.
theorem qualitativeAncestry (Primitive : A → Prop) (Presence : Q → Prop)
    (Ancestry : A → Q → Prop)
    (genesisSource : ∀ q, Presence q → ∃ a, Primitive a ∧ Ancestry a q)
    (q : Q) (hq : Presence q) : ∃ a, Primitive a ∧ Ancestry a q :=
  genesisSource q hq

def AG (Grounding : A → Q → W → Prop) (w : W) : Prop :=
  ∃ q a, Grounding a q w

def Chain (Grounding : A → Q → W → Prop) (Stab : Q → R → W → Prop)
    (Realization : Q → R → M → W → Prop) (a : A) (q : Q) (r : R) (m : M) (w : W) : Prop :=
  Grounding a q w ∧ Stab q r w ∧ Realization q r m w

-- AMWAN: the material predicate itself is independent of the affect predicate.
theorem amwan (ActualMaterial Theatre : M → W → Prop)
    (Grounding : A → Q → W → Prop) (Stab : Q → R → W → Prop)
    (Realization : Q → R → M → W → Prop)
    (amtb : ∀ m w, ActualMaterial m w → Theatre m w)
    (aca : ∀ m w, Theatre m w → ∃ q a r, Chain Grounding Stab Realization a q r m w) :
    ∀ m w, ActualMaterial m w → AG Grounding w := by
  intro m w hm
  obtain ⟨q,a,r,h⟩ := aca m w (amtb m w hm)
  exact ⟨q,a,h.1⟩

theorem cwLamwan (ActualMaterial : M → W → Prop) (Grounding : A → Q → W → Prop)
    (LocalFormation : Member → W → Prop)
    (am : ∀ m w, ActualMaterial m w → AG Grounding w)
    (cwmi : ∀ x w, LocalFormation x w → ∃ m, ActualMaterial m w) :
    ∀ w, ¬ AG Grounding w → ∀ x, ¬ LocalFormation x w := by
  intro w hn x hx
  obtain ⟨m,hm⟩ := cwmi x w hx
  exact hn (am m w hm)

-- DRACS: independent role individuation and realization, plus permitted
-- transitivity of constitutive priority. Chain alone does not imply direction.
theorem dracs (Grounding : A → Q → W → Prop)
    (Individuation : A → R → W → Prop) (Realizer : M → R → Q → W → Prop)
    (DirectedAR : A → R → W → Prop) (DirectedRM : R → M → W → Prop)
    (DirectedAM : A → M → W → Prop)
    (a : A) (q : Q) (r : R) (m : M) (w : W)
    (ha : Grounding a q w) (hi : Individuation a r w) (hm : Realizer m r q w)
    (ar : Grounding a q w → Individuation a r w → DirectedAR a r w)
    (rm : Realizer m r q w → DirectedRM r m w)
    (trans : DirectedAR a r w → DirectedRM r m w → DirectedAM a m w) :
    DirectedAM a m w :=
  trans (ar ha hi) (rm hm)

-- MACS packages independent necessity and directional source certificates.
theorem macs (Necessary DirectedSource : M → W → Prop)
    (m : M) (w : W) (n : Necessary m w) (d : DirectedSource m w) :
    DirectedSource m w ∧ Necessary m w := ⟨d,n⟩

-- A rational role depends on affect; no claim about all formal calculations.
theorem noAffectNoGuardian (AffectPresent : W → Prop) (GuardianRole : R → W → Prop)
    (roleSource : ∀ r w, GuardianRole r w → AffectPresent w) :
    ∀ w, ¬ AffectPresent w → ∀ r, ¬ GuardianRole r w := by
  intro w hn r hr
  exact hn (roleSource r w hr)
end Affect

section NarrativeAndLove
variable {Form : Type u} {Ground : Type v}

-- PNMT: the minimal narrative bridge and operative role bridge are explicit.
theorem pnmt (NonUltimate Objectifiable Manifest Proto Role Operative : Form → Prop)
    (Grounded : Form → Ground → Prop) (PCG : Ground → Prop)
    (x : Form) (g : Ground) (hn : NonUltimate x) (ho : Objectifiable x)
    (hm : Manifest x) (hg : Grounded x g) (hc : PCG g)
    (nbmin : Objectifiable x → Manifest x → Proto x)
    (role : Proto x → Role x) (mor : Role x → Manifest x → Operative x) :
    NonUltimate x ∧ Proto x ∧ Operative x ∧ Grounded x g ∧ PCG g := by
  have hp := nbmin ho hm
  exact ⟨hn, hp, mor (role hp) hm, hg, hc⟩

-- CNMT strong variant: proof-grade conscious aspect is not given for free.
theorem cnmt (PhenomenalNarrative : Form → Ground → Prop)
    (PCG FullBridgeSetCA ConsciousAspect : Ground → Prop)
    (x : Form) (g : Ground) (hn : PhenomenalNarrative x g)
    (hc : PCG g) (hb : FullBridgeSetCA g)
    (bridge : PCG g → FullBridgeSetCA g → ConsciousAspect g) :
    PhenomenalNarrative x g ∧ ConsciousAspect g :=
  ⟨hn, bridge hc hb⟩

inductive ManifestGrammar where
  | love
  | pain

structure CoreReading (BLP : Type u) where
  core : BLP
  grammar : ManifestGrammar

def CoreSame {BLP : Type u} (a b : CoreReading BLP) : Prop :=
  a.core = b.core ∧ a.grammar ≠ b.grammar

-- Love* and Pain* as two grammars of the SAME assumed BLP role.
-- This is a semantic co-reference result; it asserts no episodic pain.
theorem lovePainCore {BLP : Type u} (b : BLP) :
    CoreSame (⟨b, ManifestGrammar.love⟩ : CoreReading BLP)
      ⟨b, ManifestGrammar.pain⟩ := by
  constructor
  · rfl
  · intro h; cases h

-- Love presence does not imply recognition; recognition needs contrast.
theorem loveRecognitionContrast (Recognized Contrast : Form → Prop)
    (crdn : ∀ x, Recognized x → Contrast x) :
    ∀ x, ¬ Contrast x → ¬ Recognized x := by
  intro x h hc
  exact h (crdn x hc)
end NarrativeAndLove

-- Infinite consistency witness for the count projection: every mode has
-- its own natural-number-indexed carriers. This is a model, not cosmology.
theorem infiniteCarrierModel {Mode : Type u} :
    RAScount (fun (_ : Mode) => True)
      (fun (m : Mode) (c : Mode × Nat) => c.1 = m) := by
  intro m _ n
  refine ⟨fun i => (m, i.val), ?_, ?_⟩
  · intro i j h
    apply Fin.ext
    exact congrArg Prod.snd h
  · intro i; rfl

-- Verification commands below inspect the combined source.
-- print axioms reports kernel-level dependencies, NOT the substantive local
-- premises in theorem signatures. Inspect both the signature and this report.
#print axioms sici1a
#print axioms sici1b
#print axioms mpsg
#print axioms szRasIff
#print axioms universalPhysicalWorldfold
#print axioms culu
#print axioms cgtvRoleEquiv
#print axioms ipsc
#print axioms amwan
#print axioms cwLamwan
#print axioms dracs
#print axioms pnmt
#print axioms cnmt
#print axioms lovePainCore
#print axioms infiniteCarrierModel

end DreamAudit


/-! ## CoreAudit_Stage2_Lean419.lean -/


/- Second-stage reconstruction of the 2026-09-22 appendix.
   R5.1, R5.2, C1/C2, 98A, MPSG and Worldfold.
   This file deliberately contains no user-declared axioms or proof placeholders.
   This section is checked as part of the combined source.
   All claims are about the stated formal models, not empirical cosmology. -/
namespace DreamAuditStage2
universe u v w

section BoundAudit
variable {M : Type u}

-- Witness means n+1 distinct actual carriers in a FIXED diagnostic scope.
-- We abstract that already-defined predicate to isolate the logical issue.
def Saturated (Registered : M → Prop) (Witness : M → Nat → Prop) : Prop :=
  ∀ m, Registered m → ∀ n, Witness m n

def BRC (Zero : Prop) (Registered : M → Prop)
    (Witness Qualified : M → Nat → Prop) : Prop :=
  ∀ m n, Registered m → Zero → ¬ Witness m n → Qualified m n

-- If an actual upper bound is itself reality-qualified, and its strict
-- shadow is actual in precisely the same count scope, it contradicts the bound.
theorem activeBoundImpossible (W Q R : Prop)
    (bound : ¬ W) (qual : Q) (a2a3 : Q → R) (a8 : R → W) : False :=
  bound (a8 (a2a3 qual))

-- A negative descriptive fact is NOT automatically a reality-qualified cap.
theorem zeroToSaturation (Zero : Prop) (Reg : M → Prop)
    (W Q R : M → Nat → Prop)
    (brc : BRC Zero Reg W Q)
    (a2a3 : ∀ m n, Q m n → R m n)
    (a8 : ∀ m n, R m n → W m n) :
    Zero → Saturated Reg W := by
  classical
  intro hz m hm n
  by_cases hw : W m n
  · exact hw
  · exact a8 m n (a2a3 m n (brc m n hm hz hw))

-- Important dependency audit: under the operative-shadow and count semantics,
-- BRC has exactly the inferential strength of Zero -> Saturated.
-- This equivalence is not an accusation of textual circularity: BRC could
-- still be independently justified by substantive ontology.
theorem brcStrength (Zero : Prop) (Reg : M → Prop)
    (W Q R : M → Nat → Prop)
    (a2a3 : ∀ m n, Q m n → R m n)
    (a8 : ∀ m n, R m n → W m n) :
    BRC Zero Reg W Q ↔ (Zero → Saturated Reg W) := by
  constructor
  · intro hb; exact zeroToSaturation Zero Reg W Q R hb a2a3 a8
  · intro hs m n hm hz hn
    exact False.elim (hn (hs hz m hm n))

-- Constructive conclusion when classical double-negation elimination is not used.
theorem zeroToDoubleNegWitness (Zero : Prop) (Reg : M → Prop)
    (W Q R : M → Nat → Prop) (brc : BRC Zero Reg W Q)
    (a2a3 : ∀ m n, Q m n → R m n)
    (a8 : ∀ m n, R m n → W m n) :
    Zero → ∀ m, Reg m → ∀ n, ¬ ¬ W m n := by
  intro hz m hm n hn
  exact hn (a8 m n (a2a3 m n (brc m n hm hz hn)))

-- If every absent witness qualified WITHOUT Zero, saturation would follow
-- without Zero. This isolates what the StrictZero premise must actually do.
theorem unconditionalPromotionCollapses (Reg : M → Prop)
    (W Q R : M → Nat → Prop)
    (promote : ∀ m n, Reg m → ¬ W m n → Q m n)
    (a2a3 : ∀ m n, Q m n → R m n)
    (a8 : ∀ m n, R m n → W m n) : Saturated Reg W := by
  classical
  intro m hm n
  by_cases hw : W m n
  · exact hw
  · exact a8 m n (a2a3 m n (promote m n hm hw))

-- Alternative sufficient bridge: a missing count entails a determinate
-- owner, not merely a descriptive bound. This must be independently defended.
theorem ownerPromotionSuffices (Owner : Prop) (Reg : M → Prop)
    (W : M → Nat → Prop)
    (promote : ∀ m n, Reg m → ¬ W m n → Owner)
    (zero : ¬ Owner) : Saturated Reg W := by
  classical
  intro m hm n
  by_cases hw : W m n
  · exact hw
  · exact False.elim (zero (promote m n hm hw))

-- General witness model. Arbitrarily many carriers exist for 'true', but
-- no carrier for 'false'. Registration and the count interpretation are fixed.
def ActualCarrier (m : Bool) (_c : Nat) : Prop := m = true

def CountWitness (m : Bool) (n : Nat) : Prop :=
  ∃ f : Fin (n+1) → Nat, (∀ i j, f i = f j → i = j) ∧
    (∀ i, ActualCarrier m (f i))

theorem populatedModeUnbounded (n : Nat) : CountWitness true n := by
  refine ⟨fun i => i.val, ?_, ?_⟩
  · intro i j h; exact Fin.ext h
  · intro _; rfl

theorem emptyModeNoWitness (n : Nat) : ¬ CountWitness false n := by
  intro h
  obtain ⟨f, _, hf⟩ := h
  have bad : false = true := hf ⟨0, Nat.zero_lt_succ n⟩
  cases bad

-- Nonempty infinite diagnostic model: no owner, both modes registered,
-- all actual count-shadow implications are satisfied (vacuously for the
-- absent mode); nonetheless RAS fails. Not a model of the strong BRC.
theorem partialSaturationCountermodel :
    (¬ False) ∧ (∀ n, CountWitness true n) ∧
    (¬ Saturated (fun (_ : Bool) => True) CountWitness) := by
  refine ⟨(fun h => h), populatedModeUnbounded, ?_⟩
  intro hs
  exact emptyModeNoWitness 0 (hs false True.intro 0)

end BoundAudit

section ModelM0
-- R5.2 constructive infinite product model. No empirical-world assumption.
inductive EvidenceState where
  | t | f | b | n

inductive TemporalMode where
  | sim | nonsim | atemporal

def EvidenceState.support : EvidenceState → Bool × Bool
  | .t => (true, false)
  | .f => (false, true)
  | .b => (true, true)
  | .n => (false, false)

def Carrier (M : Type u) := M × EvidenceState × TemporalMode × Nat

def AtState {M : Type u} (m : M) (s : EvidenceState) (t : TemporalMode)
    (c : Carrier M) : Prop := c.1 = m ∧ c.2.1 = s ∧ c.2.2.1 = t

-- An explicit witness function, not an inductive extrapolation from tests.
theorem m0AllCounts {M : Type u} (m : M) (s : EvidenceState)
    (t : TemporalMode) (n : Nat) :
    ∃ f : Fin (n+1) → Carrier M,
      (∀ i j, f i = f j → i = j) ∧ (∀ i, AtState m s t (f i)) := by
  refine ⟨fun i => (m,s,t,i.val), ?_, ?_⟩
  · intro i j hij
    apply Fin.ext
    exact congrArg (fun c : Carrier M => c.2.2.2) hij
  · intro i; exact ⟨rfl,rfl,rfl⟩

-- FDE: the both-supported state designates both P and its object negation;
-- the neither-supported state does not designate Q.
theorem m0NonExplosion :
    ∃ p q : EvidenceState,
      p.support.1 = true ∧ p.support.2 = true ∧ q.support.1 = false :=
  ⟨.b,.n,rfl,rfl,rfl⟩

end ModelM0

section OntologyAudit
variable {R : Type u}

-- Registered and Internal are separate predicates in this interface. The classify premise connects
-- the independently supplied Internal predicate to a constitutive witness.
def IntrinsicComplete (Registered : R → Prop) (Truthmaker : R → R → Prop)
    (r : R) : Prop := ∀ h, Truthmaker h r → Registered h

theorem orcViaPositiveExternalWitness
    (Registered Internal : R → Prop) (Truthmaker : R → R → Prop)
    (gConscious : Prop) (cg : gConscious)
    (classify : ∀ r, gConscious → Registered r → ¬ Internal r →
      ∃ h, Truthmaker h r ∧ ¬ Registered h) :
    ∀ r, Registered r → IntrinsicComplete Registered Truthmaker r → Internal r := by
  classical
  intro r hr hc
  by_cases hi : Internal r
  · exact hi
  · obtain ⟨h, ht, hn⟩ := classify r cg hr hi
    exact False.elim (hn (hc h ht))

-- Exact equivalence: if all registered constitutive truthmakers are present,
-- ORC is equivalent to a genuine external-truthmaker witness requirement.
-- Classical metalanguage only; no assumption of local experience.
theorem orcWitnessStrength
    (Registered Internal : R → Prop) (Truthmaker : R → R → Prop) :
    (∀ r, Registered r → IntrinsicComplete Registered Truthmaker r → Internal r) ↔
    (∀ r, Registered r → ¬ Internal r →
      ∃ h, Truthmaker h r ∧ ¬ Registered h) := by
  classical
  constructor
  · intro horc r hr hi
    apply Classical.byContradiction
    intro hn
    apply hi
    apply horc r hr
    intro h ht
    apply Classical.byContradiction
    intro hnr
    exact hn ⟨h, ht, hnr⟩
  · intro h r hr hc
    apply Classical.byContradiction
    intro hi
    obtain ⟨t, ht, hn⟩ := h r hr hi
    exact hn (hc t ht)

-- Both roots satisfy this section's IntrinsicComplete. ConsciousKind is separately defined as r = true
-- and marks just one. This tests an added classification against inclusion. The main theorem defines
-- belonging through experiential criteria and the entire constitutive path.
def AllRegistered (_ : Bool) : Prop := True
def SelfTruthmaker (h r : Bool) : Prop := h = r
def ConsciousKind (r : Bool) : Prop := r = true

theorem completeLedgerMixedKind :
    (∀ r, AllRegistered r ∧ IntrinsicComplete AllRegistered SelfTruthmaker r) ∧
    (∃ r, AllRegistered r ∧ ConsciousKind r) ∧
    (∃ r, AllRegistered r ∧ ¬ ConsciousKind r) := by
  refine ⟨?_, ⟨true, True.intro, rfl⟩, ⟨false, True.intro, ?_⟩⟩
  · intro r; exact ⟨True.intro, fun _ _ => True.intro⟩
  · intro h; cases h
end OntologyAudit

section TypedWorldfold
variable {C : Type u} {W : Type v} {G : Type w}

-- A7 syntax: a constructor can be formed without a world witness.
inductive Mode (Content : Type u) where
  | ordinary : Content → Mode Content
  | physical : Content → Mode Content

-- The semantics of a physical mode IS the existential, not a separate
-- Worldfold-specific axiom. This is the current book's design, not the old
-- opaque carrier -> world bridge.
def Denote (Manifest : C → Prop) (Independent : W → Prop)
    (Grammar : W → G) (Literal : W → G → C → Prop) : Mode C → Prop
  | .ordinary c => Manifest c
  | .physical c => ∃ w, Independent w ∧ Literal w (Grammar w) c

theorem typedWorldfold (Manifest : C → Prop) (Independent : W → Prop)
    (Grammar : W → G) (Literal : W → G → C → Prop)
    (Reg : Mode C → Prop)
    (formation : ∀ c, Manifest c → Reg (.physical c))
    (actualSaturation : ∀ m, Reg m → Denote Manifest Independent Grammar Literal m) :
    ∀ c, Manifest c → ∃ w, Independent w ∧ Literal w (Grammar w) c := by
  intro c hc
  exact actualSaturation (.physical c) (formation c hc)

-- Counterexample to formation alone: registered syntax with no independent
-- physical world, while an ordinary manifestation is present.
theorem formationNotExistence :
    (∀ c : Unit, (fun (_ : Mode Unit) => True) (.physical c)) ∧
    Denote (fun (_ : Unit) => True) (fun (_ : Unit) => False)
      (fun _ => ()) (fun _ _ _ => True) (.ordinary ()) ∧
    ¬ Denote (fun (_ : Unit) => True) (fun (_ : Unit) => False)
      (fun _ => ()) (fun _ _ _ => True) (.physical ()) := by
  refine ⟨(fun _ => True.intro), True.intro, ?_⟩
  intro h
  obtain ⟨_, hfalse, _⟩ := h
  exact hfalse
end TypedWorldfold

section TerminalAudit
-- AFI = automatic frameworkless terminal immunity, not all finality.
-- Scope-level certification can coexist with a boundary. No logical conflict
-- follows until one proves the stronger terminal-success exclusion bridge.
theorem noAutomaticNotNoFinal :
    ∃ Claim Boundary AFI Final : Prop,
      Claim ∧ Boundary ∧ ¬ AFI ∧ Final ∧ (Boundary → ¬ AFI) := by
  exact ⟨True, True, False, True, True.intro, True.intro,
    (fun h => h), True.intro, (fun _ h => h)⟩

theorem terminalNoGo (Claim Boundary NoAdequate Final : Prop)
    (tdd : Claim → Boundary ∨ NoAdequate)
    (noBoundaryFinal : Boundary → ¬ Final)
    (noInadequateFinal : NoAdequate → ¬ Final) : Claim → ¬ Final := by
  intro hc hf
  cases tdd hc with
  | inl hb => exact noBoundaryFinal hb hf
  | inr hn => exact noInadequateFinal hn hf

-- Dual certificate: prior independent given + structural exclusion of final
-- certification. No inference from generic unprovability to truth.
theorem twoCertificates (Given Claim Boundary NoAdequate Final : Prop)
    (given : Given) (tdd : Claim → Boundary ∨ NoAdequate)
    (noBoundaryFinal : Boundary → ¬ Final)
    (noInadequateFinal : NoAdequate → ¬ Final) : Given ∧ (Claim → ¬ Final) :=
  ⟨given, terminalNoGo Claim Boundary NoAdequate Final tdd noBoundaryFinal noInadequateFinal⟩
end TerminalAudit

section MPSGAudit
variable {A : Type u}
-- Attainment need not be postulated if a nonempty finite list is supplied
-- and the declared selection comparison is a total preorder.
theorem finiteAttainment (le : A → A → Prop)
    (refl : ∀ a, le a a) (trans : ∀ a b c, le a b → le b c → le a c)
    (total : ∀ a b, le a b ∨ le b a) :
    ∀ a (xs : List A), ∃ b, b ∈ a :: xs ∧ ∀ z, z ∈ a :: xs → le z b := by
  intro a xs
  induction xs generalizing a with
  | nil =>
    refine ⟨a, by simp, ?_⟩
    intro z hz
    have he : z = a := by simpa using hz
    subst z
    exact refl a
  | cons x xs ih =>
    obtain ⟨b, hb, htop⟩ := ih x
    rcases total a b with hab | hba
    · refine ⟨b, List.mem_cons_of_mem a hb, ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with he | hm
      · subst z; exact hab
      · exact htop z hm
    · refine ⟨a, by simp, ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with he | hm
      · subst z; exact refl a
      · exact trans z b a (htop z hm) hba

-- Infinite total order has no attained maximum (ordinary natural numbers).
theorem natNoMaximum : ¬ ∃ b : Nat, ∀ z : Nat, z ≤ b := by
  intro h
  obtain ⟨b, hb⟩ := h
  exact Nat.not_succ_le_self b (hb (Nat.succ b))
end MPSGAudit

#print axioms brcStrength
#print axioms orcWitnessStrength
#print axioms typedWorldfold
#print axioms finiteAttainment
#print axioms m0AllCounts
end DreamAuditStage2


/-! ## CoreAudit_Stage3.lean -/


/- Stage 3: SCPT / GARB / MSRB; count-lifting; A7 vs admissible
   positive states; structural terminal proof; based on appendix pp. 38,
   48-51, 62-63, 561-566, 579. No user axioms or proof holes.
   This section is checked as part of the combined source.
   Classical reasoning is confined to the explicitly marked theorems.
   'Not' below is metalanguage negation, not FDE object negation. -/
namespace DreamAuditStage3
universe u v w

section SCPT
variable {C : Type u} {K : Type v}

def GlobalAbsence (Manifest : C → K → Prop) (c : C) : Prop :=
  ∀ k, ¬ Manifest c k

def HasManifest (Manifest : C → K → Prop) (c : C) : Prop :=
  ∃ k, Manifest c k

-- This equivalence, unlike the positive existential from ¬GA,
-- does not require classical double-negation elimination.
theorem absenceIffNoWitness (Manifest : C → K → Prop) (c : C) :
    GlobalAbsence Manifest c ↔ ¬ HasManifest Manifest c := by
  constructor
  · intro h he
    obtain ⟨k, hk⟩ := he
    exact h k hk
  · intro h k hk
    exact h ⟨k, hk⟩

-- D = real determination; S = actual constitutive shadow.
-- U includes the particular AASL/structural-shadow and constitutive
-- difference obligations, rather than asserting them from mere syntax.
-- MSRB is given its faithful meta-level reading: S implies ¬GA.
theorem scptWeak (Addr : C → Prop) (Manifest : C → K → Prop)
    (D S : C → Prop)
    (garb : ∀ c, Addr c → GlobalAbsence Manifest c → D c)
    (u : ∀ c, Addr c → D c → S c)
    (msrb : ∀ c, S c → ¬ GlobalAbsence Manifest c) :
    ∀ c, Addr c → ¬ ¬ HasManifest Manifest c := by
  intro c hc hn
  have ha := (absenceIffNoWitness Manifest c).2 hn
  exact (msrb c (u c hc (garb c hc ha))) ha

theorem scptClassical (Addr : C → Prop) (Manifest : C → K → Prop)
    (D S : C → Prop)
    (garb : ∀ c, Addr c → GlobalAbsence Manifest c → D c)
    (u : ∀ c, Addr c → D c → S c)
    (msrb : ∀ c, S c → ¬ GlobalAbsence Manifest c) :
    ∀ c, Addr c → HasManifest Manifest c := by
  classical
  intro c hc
  by_cases h : HasManifest Manifest c
  · exact h
  · exact False.elim (scptWeak Addr Manifest D S garb u msrb c hc h)

-- For a fixed addressable content, GARB has exactly the strength of
-- the constructive non-absence conclusion once U and MSRB are fixed.
theorem garbStrength (A D S : Prop) (u : D → S) (m : S → ¬ A) :
    (A → D) ↔ ¬ A := by
  constructor
  · intro g a; exact (m (u (g a))) a
  · intro h a; exact False.elim (h a)

-- Dual audit: once GARB and U are fixed, the faithful MSRB bridge has
-- exactly the strength of non-absence. These are dependency audits,
-- not independent derivations of either metaphysical premise.
theorem msrbStrength (A D S : Prop) (g : A → D) (u : D → S) :
    (S → ¬ A) ↔ ¬ A := by
  constructor
  · intro m a; exact (m (u (g a))) a
  · intro h _; exact h

-- Only the composition on the absence branch is required.
theorem minimalSCPT (A D S : Prop) (g : A → D) (u : A → D → S)
    (m : S → ¬ A) : ¬ A := by
  intro a
  exact (m (u a (g a))) a

end SCPT

section Countermodels

-- An actual carrier domain is nonempty (Nat); ordinary content is
-- present at each carrier, whereas the other content is absent everywhere.
-- D and S can be genuine predicates of absence/its boundary without
-- their being positive witnesses. This is a model of the weakened
-- interface, NOT of SCPT with the full faithful MSRB.
def Manifest (c : Bool) (_k : Nat) : Prop := c = true

def Determination (c : Bool) : Prop := GlobalAbsence Manifest c

def BoundaryShadow (c : Bool) : Prop := GlobalAbsence Manifest c

theorem presentHasWitness : HasManifest Manifest true := ⟨0, rfl⟩

theorem absentHasNoWitness : ¬ HasManifest Manifest false := by
  intro h
  obtain ⟨_, hk⟩ := h
  cases hk

theorem absentIsGlobal : GlobalAbsence Manifest false :=
  (absenceIffNoWitness Manifest false).2 absentHasNoWitness

-- GARB and U hold universally, and the absent mode has a real
-- determination and its declared boundary. The missing bridge is MSRB.
theorem boundaryNotActualOpposite :
    (∀ c, GlobalAbsence Manifest c → Determination c) ∧
    (∀ c, Determination c → BoundaryShadow c) ∧
    BoundaryShadow false ∧
    ¬ (∀ c, BoundaryShadow c → ¬ GlobalAbsence Manifest c) := by
  refine ⟨(fun _ h => h), (fun _ h => h), absentIsGlobal, ?_⟩
  intro m
  exact (m false absentIsGlobal) absentIsGlobal

-- Concrete contrast: an actual state at 0, a distinct counterfactual
-- candidate at 1. The latter belongs to the alternative space, not the
-- actual inventory. A real boundary relation need not instantiate it.
def ActualState (n : Nat) : Prop := n = 0

def Contrast (n : Nat) : Prop := n = 1

theorem contrastWithoutRealization :
    ActualState 0 ∧ Contrast 1 ∧ ¬ ActualState 1 := by
  refine ⟨rfl, rfl, ?_⟩
  intro h
  cases h

end Countermodels

section CountLift
variable {M : Type u} {C : Type v} {K : Type w}

def Saturation (Reg : M → Prop) (W : M → Nat → Prop) : Prop :=
  ∀ m, Reg m → ∀ n, W m n

-- SCPT can be lifted to all finite thresholds if the addressable
-- language contains a faithful encoding for each count-witness claim.
-- This is NOT the assertion that the current book proves that encoding.
-- No Zero premise appears: general SCPT plus this closure already suffices.
theorem scptCountLift (Reg : M → Prop) (W : M → Nat → Prop)
    (Addr : C → Prop) (Man : C → K → Prop) (encode : M → Nat → C)
    (formation : ∀ m n, Reg m → Addr (encode m n))
    (sound : ∀ m n, HasManifest Man (encode m n) → W m n)
    (scpt : ∀ c, Addr c → HasManifest Man c) : Saturation Reg W := by
  intro m hm n
  exact sound m n (scpt (encode m n) (formation m n hm))

-- Constructive counterpart: only double-negated witness from weak SCPT.
theorem scptCountLiftWeak (Reg : M → Prop) (W : M → Nat → Prop)
    (Addr : C → Prop) (Man : C → K → Prop) (encode : M → Nat → C)
    (formation : ∀ m n, Reg m → Addr (encode m n))
    (sound : ∀ m n, HasManifest Man (encode m n) → W m n)
    (scpt : ∀ c, Addr c → ¬ ¬ HasManifest Man c) :
    ∀ m, Reg m → ∀ n, ¬ ¬ W m n := by
  intro m hm n hn
  exact scpt (encode m n) (formation m n hm) (fun h => hn (sound m n h))

-- One actual witness per content does not imply arbitrarily many distinct
-- witnesses for that content. Exactly one carrier (Unit) is enough to
-- satisfy the unlifted existential theorem.
theorem oneNotTwo :
    (∃ _c : Unit, True) ∧ ¬ (∃ a b : Unit, a ≠ b) := by
  refine ⟨⟨(), True.intro⟩, ?_⟩
  intro h
  obtain ⟨a,b,hab⟩ := h
  cases a
  cases b
  exact hab rfl

end CountLift

section Admissibility

-- Model of the registered-state distinction in R5, not of the additional
-- positive-admissibility requirement for every physical-literal mode.
inductive Status where
  | t | f | b | n

-- The first mode is a base-like mode with all four states admissible.
-- The second is a composite mode with only a negative state admissible.
def Allowed (m : Bool) (s : Status) : Prop := m = true ∨ s = .f

def Positive (s : Status) : Prop := s = .t ∨ s = .b

-- Each realized carrier has a natural-number diagnostic index.
def Realizes (m : Bool) (s : Status) (_k : Nat) : Prop := Allowed m s

def ForbiddenTokenReal (m : Bool) (s : Status) : Prop := ¬ Allowed m s

theorem everyModeHasAllowed : ∀ m, ∃ s, Allowed m s := by
  intro m
  exact ⟨.f, Or.inr rfl⟩

theorem allAllowedUnbounded : ∀ m s, Allowed m s → ∀ n : Nat,
    ∃ f : Fin (n+1) → Nat,
      (∀ i j, f i = f j → i = j) ∧ (∀ i, Realizes m s (f i)) := by
  intro m s h n
  refine ⟨fun i => i.val, ?_, ?_⟩
  · intro i j hij; exact Fin.ext hij
  · intro _; exact h

theorem forbiddenTokenNotState :
    ForbiddenTokenReal false .t ∧ ¬ (∃ k, Realizes false .t k) := by
  have h : ¬ Allowed false .t := by
    intro ha
    rcases ha with h1 | h2
    · cases h1
    · cases h2
  exact ⟨h, fun he => by obtain ⟨_, he'⟩ := he; exact h he'⟩

theorem noPositiveForSecondMode :
    ¬ (∃ s, Positive s ∧ ∃ k, Realizes false s k) := by
  intro h
  obtain ⟨s, hp, k, hr⟩ := h
  rcases hp with ht | hb
  · cases ht
    exact (forbiddenTokenNotState.2) ⟨k, hr⟩
  · cases hb
    rcases hr with h1 | h2
    · cases h1
    · cases h2

-- Strongest useful abstraction of Worldfold: formation, admissible positive
-- state, RAS witness, then faithful physical interpretation.
-- Positive admissibility may be derivable from the declared mode typing;
-- if not, it is an explicit missing obligation rather than a hidden axiom.
theorem worldfoldFromAdmissible {Content : Type u} {Mode : Type v}
    {World : Type w} (Manifest : Content → Prop) (physical : Content → Mode)
    (Reg : Mode → Prop) (Adm Actual : Mode → Status → Prop)
    (Ind : World → Prop) (Lit : World → Content → Prop)
    (formation : ∀ c, Manifest c → Reg (physical c))
    (positiveAdmissible : ∀ c, Manifest c → ∃ s, Positive s ∧ Adm (physical c) s)
    (ras : ∀ m s, Reg m → Adm m s → Actual m s)
    (sound : ∀ c s, Positive s → Actual (physical c) s → ∃ w, Ind w ∧ Lit w c) :
    ∀ c, Manifest c → ∃ w, Ind w ∧ Lit w c := by
  intro c hc
  obtain ⟨s, hs, ha⟩ := positiveAdmissible c hc
  exact sound c s hs (ras (physical c) s (formation c hc) ha)

-- EWP reverse direction: an excluded witness must be the SAME token
-- that saturation realizes. If the excluded state is inadmissible,
-- a realized higher-order impossibility token alone cannot refute its absence.
theorem reverseSameToken {Candidate : Type u} {Token : Type v}
    (Owner : Candidate → Prop) (Admitted Actual : Token → Prop)
    (ewp : ∀ f, Owner f → ∃ t, Admitted t ∧ ¬ Actual t)
    (ras : ∀ t, Admitted t → Actual t) : ∀ f, ¬ Owner f := by
  intro f hf
  obtain ⟨t, ha, he⟩ := ewp f hf
  exact he (ras t ha)

theorem reverseDifferentTokenCountermodel :
    (∀ m s, Allowed m s → ∃ k, Realizes m s k) ∧
    ForbiddenTokenReal false .t ∧ ¬ (∃ k, Realizes false .t k) :=
  ⟨fun _ _ h => ⟨0,h⟩, forbiddenTokenNotState⟩

-- Unrestricted registration of all *meta-level propositions* and faithful
-- positive realization would be inconsistent. This is NOT FDE object logic:
-- a locally both-supported formula is not Lean.False.
theorem unrestrictedMetaSaturationImpossible
    (Reg : Prop → Prop) (Actual : Prop → Prop)
    (registerFalse : Reg False) (sat : ∀ p, Reg p → Actual p)
    (faithful : ∀ p, Actual p → p) : False :=
  faithful False (sat False registerFalse)

end Admissibility

section TerminalAudit
variable {P : Type u}

-- STLB's narrow proof: successful finalization must both objectify and
-- retain its license; for a nonobjectifiable ground those are incompatible.
-- The role incompatibility is explicit, not inferred from proof failure.
theorem terminalNoGo (NonObj : Prop) (Final Obj License : P → Prop)
    (ground : NonObj)
    (successObj : ∀ p, Final p → Obj p)
    (successLicense : ∀ p, Final p → License p)
    (stlb : ∀ p, NonObj → Obj p → ¬ License p) : ∀ p, ¬ Final p := by
  intro p h
  exact (stlb p ground (successObj p h)) (successLicense p h)

-- The independent first certificate survives withdrawal of terminal license.
theorem twoCertificates (First NonObj : Prop) (Final Obj License : P → Prop)
    (first : First) (ground : NonObj)
    (successObj : ∀ p, Final p → Obj p)
    (successLicense : ∀ p, Final p → License p)
    (stlb : ∀ p, NonObj → Obj p → ¬ License p) : First ∧ (∀ p, ¬ Final p) :=
  ⟨first, terminalNoGo NonObj Final Obj License ground successObj successLicense stlb⟩

-- Converse fails: no final proof may be due to an incomplete proof system.
-- In this interface, first certificate is true, nonobjectifiability false,
-- and the proof-success predicate empty. This does not model full STLB's
-- ontological grounds; it shows why failure cannot establish them alone.
theorem failureNotNonObjectifiable :
    True ∧ (∀ _p : Unit, ¬ False) ∧ ¬ False :=
  ⟨True.intro, fun _ h => h, fun h => h⟩

end TerminalAudit

end DreamAuditStage3


/-! ## R51_BoundQualification_Audit.lean -/


/- R5.1 (pp. 50–51) and F.1 (p. 563), restricted to one fixed registered,
   count-applicable mode/state/scope and one cutoff.
   sz = no exclusive terminal owner; W = at least n+1 actual witnesses;
   G = the bound governs complete reality (not merely a census);
   Q = reality-qualified bound; S = operative strict count-shadow.
   G is an independent predicate, not defined as an extensional tally. -/
namespace R51

theorem operativeBridgeWithExtraStep
    (Z W G Q S : Prop)
    (fromInventory : Z → ¬ W → G)
    (qualify : G → Q) (shadow : Q → S) (realize : S → W) :
    Z → ¬ ¬ W := by
  intro zero absent
  exact absent (realize (shadow (qualify (fromInventory zero absent))))

theorem operativeBridgeClassical
    (Z W G Q S : Prop)
    (fromInventory : Z → ¬ W → G)
    (qualify : G → Q) (shadow : Q → S) (realize : S → W) :
    Z → W := by
  classical
  intro zero
  exact Classical.byContradiction (operativeBridgeWithExtraStep
    Z W G Q S fromInventory qualify shadow realize zero)

-- With the downstream bridges fixed, the extra step is inferentially
-- equivalent to the intended result; this is not evidence of textual circularity.
theorem strengthOfInventoryStep
    (Z W G Q S : Prop)
    (qualify : G → Q) (shadow : Q → S) (realize : S → W) :
    (Z → ¬ W → G) ↔ (Z → ¬ ¬ W) := by
  constructor
  · intro step
    exact operativeBridgeWithExtraStep Z W G Q S step qualify shadow realize
  · intro result zero absent
    exact False.elim (result zero absent)

-- Even without strict zero, the downstream relation excludes an operative
-- governing cap that is *also true as an exhaustive cap in this scope*.
-- This does not exclude descriptive finite inventories.
theorem noGoverningTrueCap
    (W G Q S : Prop)
    (qualify : G → Q) (shadow : Q → S) (realize : S → W) :
    ¬ (G ∧ ¬ W) := by
  intro h
  exact h.2 (realize (shadow (qualify h.1)))

section Example
-- One real carrier; an uninstantiated structural extension is representable.
-- Extension is not stipulated to be actual, or even metaphysically possible.
def Actual (b : Bool) : Prop := b = false
def StructurallyEligible (_ : Bool) : Prop := True
def Zero : Prop := ∀ _ : Unit, ¬ False
def TwoActual : Prop := ∃ x y, Actual x ∧ Actual y ∧ x ≠ y
def Governs : Prop := False
def Qualified : Prop := False
def Shadow : Prop := False

theorem hasOneCarrier : ∃ x, Actual x := ⟨false, rfl⟩

theorem eligibleButUnrealized : ∃ x, StructurallyEligible x ∧ ¬ Actual x := by
  refine ⟨true, True.intro, ?_⟩
  intro h
  cases h

theorem noTwoCarriers : ¬ TwoActual := by
  rintro ⟨x, y, hx, hy, hne⟩
  exact hne (hx.trans hy.symm)

theorem qualifiedShadowRulesAllowBareFiniteCensus :
    Zero ∧ (Governs → Qualified) ∧ (Qualified → Shadow) ∧
      (Shadow → TwoActual) ∧ ¬ TwoActual ∧ ¬ Governs := by
  exact ⟨(fun _ h => h), (fun h => h), (fun h => h),
    (fun h => False.elim h), noTwoCarriers, (fun h => h)⟩

theorem counterexampleToInventoryStep :
    ¬ (Zero → ¬ TwoActual → Governs) := by
  intro step
  exact step (fun _ h => h) noTwoCarriers

end Example
end R51

#print axioms R51.operativeBridgeWithExtraStep
#print axioms R51.operativeBridgeClassical
#print axioms R51.strengthOfInventoryStep
#print axioms R51.noGoverningTrueCap
#print axioms R51.hasOneCarrier
#print axioms R51.eligibleButUnrealized
#print axioms R51.noTwoCarriers
#print axioms R51.qualifiedShadowRulesAllowBareFiniteCensus
#print axioms R51.counterexampleToInventoryStep


/-! ## R51_TypedCountShadow.lean -/


/- Appendix R5.1 steps 2–6 (pp. 50–51), UCSRT (pp. 561–562),
   F.1 (p. 563). The index σ stands for a fixed mode, local state,
   and diagnostic scope together. The audit does not reinterpret FDE
   object-level negation as Lean negation. The tally at each σ is classical. -/
namespace R51Typed

def CountMore {S C : Type} (ActualState : S → C → Prop) (σ : S) (n : Nat) : Prop :=
  ∃ f : Fin (n + 1) → C, (∀ i j, f i = f j → i = j) ∧ ∀ i, ActualState σ (f i)

inductive CountClaim where
  | atMost (n : Nat)
  | moreThan (n : Nat)

def PosActual {S C : Type} (ActualState : S → C → Prop) (σ : S) :
    CountClaim → Prop
  | .atMost n => ¬ CountMore ActualState σ n
  | .moreThan n => CountMore ActualState σ n

-- A8: unpack the positive actuality of this very claim, not a mention of it.
theorem a8 {S C : Type} (A : S → C → Prop) (σ : S) (n : Nat) :
    PosActual A σ (.moreThan n) ↔
      ∃ f : Fin (n + 1) → C, (∀ i j, f i = f j → i = j) ∧ ∀ i, A σ (f i) :=
  Iff.rfl

-- Counterfactual test portfolios are diagnostic inputs, not actual witnesses.
def Cut (n k : Nat) : Bool := decide (k ≤ n)
def DropContrast (_n _k : Nat) : Bool := true

-- Removing the distinguishing side changes how the same cutoff classifies
-- a portfolio. It does not make that portfolio actually occur.
theorem cutoffChangesUnderRemoval (n : Nat) :
    Cut n n = true ∧ Cut n (n + 1) = false ∧
      DropContrast n n = DropContrast n (n + 1) := by
  constructor
  · simp [Cut]
  · constructor
    · simp [Cut]
    · rfl

-- This audit instantiates the structural contrast for the count axis.
def Contrast (n : Nat) : Prop :=
  Cut n n = true ∧ Cut n (n + 1) = false ∧
    DropContrast n n = DropContrast n (n + 1)

-- Apply just the general A2/A3-style rules: paying for a real contrast
-- yields an operative shadow understood in the general, untyped sense.
theorem generalRulesDeliverOperative {S : Type}
    (Qual RealShadow Operative : S → Nat → Prop)
    (a2 : ∀ σ n, Qual σ n → Contrast n → RealShadow σ n)
    (a3 : ∀ σ n, RealShadow σ n → Operative σ n) :
    ∀ σ n, Qual σ n → Operative σ n := by
  intro σ n h
  exact a3 σ n (a2 σ n h (cutoffChangesUnderRemoval n))

-- This is the exact F.1 application: operate AS the positive moreThan
-- claim, at the same index. If that is how count-specific RealOperative is
-- defined, this is a typing/semantic obligation, not a new existence axiom.
theorem r51CountForward {S C : Type}
    (A : S → C → Prop) (Registered CountApplicable : S → Prop)
    (Zero : Prop) (Qual RealShadow Operative : S → Nat → Prop)
    (gapQualifies : ∀ σ n, Zero → Registered σ → CountApplicable σ →
      ¬ CountMore A σ n → Qual σ n)
    (a2 : ∀ σ n, Qual σ n → Contrast n → RealShadow σ n)
    (a3 : ∀ σ n, RealShadow σ n → Operative σ n)
    (f1CountReading : ∀ σ n, CountApplicable σ → Operative σ n →
      PosActual A σ (.moreThan n)) :
    Zero → ∀ σ, Registered σ → CountApplicable σ → ∀ n, CountMore A σ n := by
  classical
  intro zero σ reg cnt n
  apply Classical.byContradiction
  intro missing
  have h := generalRulesDeliverOperative Qual RealShadow Operative a2 a3 σ n
    (gapQualifies σ n zero reg cnt missing)
  exact missing ((a8 A σ n).mp (f1CountReading σ n cnt h))

section Separation
def OneCarrier (_σ : Unit) (c : Bool) : Prop := c = false

theorem oneHasNoTwo : ¬ CountMore OneCarrier () 1 := by
  rintro ⟨f, injective, actual⟩
  have hs : f (0 : Fin 2) = f (1 : Fin 2) :=
    (actual (0 : Fin 2)).trans (actual (1 : Fin 2)).symm
  have hne : (0 : Fin 2) ≠ (1 : Fin 2) := by decide
  exact hne (injective _ _ hs)

-- A realized counting distinction can be modeled as an actual role:
-- there is a realized diagnostic carrier, and the boundary distinguishes
-- a counterfactual larger test portfolio. These are separate facts.
def QualifiedOne (σ : Unit) (n : Nat) : Prop := PosActual OneCarrier σ (.atMost n)
def StructuralRealShadow (σ : Unit) (n : Nat) : Prop := QualifiedOne σ n ∧ Contrast n
def StructuralOperative (σ : Unit) (n : Nat) : Prop :=
  ∃ c, OneCarrier σ c ∧ Contrast n

theorem separationModel :
    (∀ σ n, QualifiedOne σ n → Contrast n → StructuralRealShadow σ n) ∧
    (∀ σ n, StructuralRealShadow σ n → StructuralOperative σ n) ∧
    QualifiedOne () 1 ∧ StructuralOperative () 1 ∧
    ¬ PosActual OneCarrier () (.moreThan 1) := by
  exact ⟨(fun _ _ q d => ⟨q,d⟩),
    (fun _ _ h => ⟨false,rfl,h.2⟩), oneHasNoTwo,
    ⟨false,rfl,cutoffChangesUnderRemoval 1⟩, oneHasNoTwo⟩

-- The countermodel targets only the inference from general structural
-- operation. It intentionally does not satisfy F.1's typed strong reading.
theorem generalOperationNotFaithfulCount :
    ¬ (∀ n, StructuralOperative () n → PosActual OneCarrier () (.moreThan n)) := by
  intro h
  exact oneHasNoTwo (h 1 ⟨false,rfl,cutoffChangesUnderRemoval 1⟩)

end Separation
end R51Typed

#print axioms R51Typed.a8
#print axioms R51Typed.cutoffChangesUnderRemoval
#print axioms R51Typed.generalRulesDeliverOperative
#print axioms R51Typed.r51CountForward
#print axioms R51Typed.oneHasNoTwo
#print axioms R51Typed.separationModel
#print axioms R51Typed.generalOperationNotFaithfulCount


/-! ## BCSR_ORC_Audit.lean -/


/- Appendix pp. 37–40, 74–75, 81, 88, 432. Interface audit, not
   a reconstruction of every book criterion or a model of the whole book. -/
namespace GroundAudit
variable {R Q : Type}

def Accounts (Exp : Q → Prop) (Bearer : R → Q → Prop) (Reg : R → Prop) : Prop :=
  ∀ q, Exp q → ∃ r, Reg r ∧ Bearer r q

def ModeQualified (Exp : Q → Prop) (Bearer : R → Q → Prop)
    (Reg QualitativeRole : R → Prop) : Prop :=
  ∀ q, Exp q → ∃ r, Reg r ∧ Bearer r q ∧ QualitativeRole r

-- APTR-style positive content: the real experience has an accounted bearer.
theorem aptrExtract (Exp : Q → Prop) (Bearer : R → Q → Prop) (Reg : R → Prop)
    (q : Q) (actual : Exp q) (complete : Accounts Exp Bearer Reg) :
    ∃ r, Reg r ∧ Bearer r q :=
  complete q actual

-- BCSR-style role qualification. Role is not the local 'has feeling' predicate.
-- The key additional clause is how bearing the actual experience in the
-- book's sense is tied to the ground's qualitative role.
theorem roleQualification (Exp : Q → Prop) (Bearer : R → Q → Prop)
    (Reg Role : R → Prop) (complete : Accounts Exp Bearer Reg)
    (semanticCriterion : ∀ r q, Reg r → Exp q → Bearer r q → Role r) :
    ModeQualified Exp Bearer Reg Role := by
  intro q actual
  obtain ⟨r, reg, bears⟩ := aptrExtract Exp Bearer Reg q actual complete
  exact ⟨r, reg, bears, semanticCriterion r q reg actual bears⟩

def CompleteResponsibility (Reg : R → Prop) (Maker : R → R → Prop) (r : R) : Prop :=
  ∀ h, Maker h r → Reg h

-- The explicit p.75 argument: an indispensable extra-ledger maker
-- is incompatible with complete responsibility.
theorem noExternalMaker (Reg : R → Prop) (Maker : R → R → Prop)
    (r : R) (full : CompleteResponsibility Reg Maker r) :
    ¬ ∃ h, Maker h r ∧ ¬ Reg h := by
  rintro ⟨h, makes, outside⟩
  exact outside (full h makes)

-- C2-style application: type independence must yield that very certificate.
theorem noAlienFromCertificate (Reg Alien : R → Prop) (Maker : R → R → Prop)
    (r : R) (full : CompleteResponsibility Reg Maker r)
    (certificate : Alien r → ∃ h, Maker h r ∧ ¬ Reg h) :
    ¬ Alien r :=
  fun alien => noExternalMaker Reg Maker r full (certificate alien)

-- C1-style application once the consciousness of the ground is qualified.
theorem orcViaConstitutiveQualifier (GroundConscious : Prop)
    (Reg Internal : R → Prop) (Maker : R → R → Prop)
    (ground : GroundConscious)
    (externalCertificate : ∀ r, GroundConscious → Reg r → ¬ Internal r →
      ∃ h, Maker h r ∧ ¬ Reg h) :
    ∀ r, Reg r → CompleteResponsibility Reg Maker r → Internal r := by
  classical
  intro r reg full
  exact Classical.byContradiction (fun outside =>
    noExternalMaker Reg Maker r full (externalCertificate r ground reg outside))

section Models
def Registered (_ : Bool) : Prop := True
def Experiences (_ : Unit) : Prop := True
def Bears (r : Bool) (_ : Unit) : Prop := r = true
def Kind (r : Bool) : Prop := r = true
def Makers (h r : Bool) : Prop := h = r

-- Only bare accounting is kept. This does not grant the stronger
-- BookCriterionC0C1, much less refute it.
theorem bookkeepingNotQualification :
    Accounts Experiences Bears Registered ∧
      ¬ ModeQualified Experiences Bears Registered (fun _ => False) := by
  refine ⟨(fun _ _ => ⟨true, True.intro, rfl⟩), ?_⟩
  intro qualified
  obtain ⟨_, _, _, impossible⟩ := qualified () True.intro
  exact impossible

-- Kind marks only true, while both roots and their makers are registered. The model tests whether
-- having a bearer with Kind entails that every registered root has Kind. Kind is a separately
-- specified predicate in this model.
theorem qualifiedLedgerNotAllRoots :
    ModeQualified Experiences Bears Registered Kind ∧
    (∀ r, Registered r ∧ CompleteResponsibility Registered Makers r) ∧
    (∃ r, Registered r ∧ ¬ Kind r) := by
  refine ⟨(fun _ _ => ⟨true, True.intro, rfl, rfl⟩),
    (fun _ => ⟨True.intro, fun _ _ => True.intro⟩),
    ⟨false, True.intro, ?_⟩⟩
  intro h
  cases h

end Models
end GroundAudit

#print axioms GroundAudit.aptrExtract
#print axioms GroundAudit.roleQualification
#print axioms GroundAudit.noExternalMaker
#print axioms GroundAudit.noAlienFromCertificate
#print axioms GroundAudit.orcViaConstitutiveQualifier
#print axioms GroundAudit.bookkeepingNotQualification
#print axioms GroundAudit.qualifiedLedgerNotAllRoots


/-! ## C2_OnticQualification.lean -/


/- Appendix C1–C2 (pp. 74–75), Q10–13 (p. 88), NCR (pp. 160, 430–432).
   This is an audit of qualification, not a definition of existence.
   The user's thesis about experienced acts is represented at the level
   of judgments, not silently transferred to their referents. -/
namespace C2Audit
variable {R : Type}

def PositiveFile (PositiveType Birth IndependentResponsibility : R → Prop)
    (Maker : R → R → Prop) (r : R) : Prop :=
  PositiveType r ∧ Birth r ∧ IndependentResponsibility r ∧ ∃ h, Maker h r

def Full (Reg : R → Prop) (Maker : R → R → Prop) : Prop :=
  ∀ r h, Reg r → Maker h r → Reg h

def Eligible (Reg : R → Prop) (Maker : R → R → Prop) (Pos : R → Prop)
    (r : R) : Prop :=
  Reg r ∧ Pos r ∧ ∃ h, Maker h r ∧ ¬ Reg h

-- Negating the type at the level of judgment does not certify an independent type.
theorem bareDenialNoFile
    (Denied PositiveType Birth Responsibility : R → Prop)
    (Maker : R → R → Prop) (r : R) (_d : Denied r) (noCert : ¬ PositiveType r) :
    ¬ PositiveFile PositiveType Birth Responsibility Maker r :=
  fun submitted => noCert submitted.1

-- Treating all available judgments as experience-mediated does not,
-- without a bridge, settle what kind their referents have.
theorem experienceMediatedJudgmentNotOnticResult :
    ∃ Denied Experienced Independent : Unit → Prop,
      (∀ x, Denied x → Experienced x) ∧ Denied () ∧ Independent () :=
  ⟨fun _ => True, fun _ => True, fun _ => True,
    fun _ h => h, True.intro, True.intro⟩

-- The ambiguity exposed: a positive file is stronger than a label,
-- but cannot alone provide a constitution-maker OUTSIDE a full ledger.
theorem noEligibleExternalFile (Reg Pos : R → Prop) (Maker : R → R → Prop)
    (closed : Full Reg Maker) :
    ∀ r, ¬ Eligible Reg Maker Pos r := by
  rintro r ⟨rr, _, h, hm, ho⟩
  exact ho (closed r h rr hm)

-- Book-shaped strong closure. The exact additional requirement is
-- explicit: an actual independent candidate must meet post-audit eligibility.
-- No claim that naming a rival, or not knowing its nature, proves this.
theorem noIndependentRival (Actual Independent Reg Pos : R → Prop)
    (Maker : R → R → Prop) (closed : Full Reg Maker)
    (surviving : ∀ r, Actual r → Independent r → Eligible Reg Maker Pos r) :
    ∀ r, Actual r → ¬ Independent r :=
  fun r ar h => noEligibleExternalFile Reg Pos Maker closed r (surviving r ar h)

-- Registered internal support can still lack local current feeling.
theorem silentSupportAllowed :
    ∃ (Reg Internal Feels : Unit → Prop),
      Reg () ∧ Internal () ∧ ¬ Feels () :=
  ⟨fun _ => True, fun _ => True, fun _ => False,
    True.intro, True.intro, fun h => h⟩

-- A successful alternative would be a positive, independently standing
-- ground that accounts for both genuine occurrence and qualitative specificity.
-- NCR here is a challenge to a stated universal conclusion, not a license
-- to infer that such a successful reduction already exists.
def QualifiedNCR {Q : Type} (Actual Pos Independent : R → Prop)
    (Experience : Q → Prop) (Derives Preserves : R → Q → Prop) : Prop :=
  ∃ r q, Actual r ∧ Pos r ∧ Independent r ∧ Experience q ∧ Derives r q ∧ Preserves r q

theorem ncrFalsifiesUniversal {Q : Type}
    (Actual Pos Independent : R → Prop) (Experience : Q → Prop)
    (Derives Preserves : R → Q → Prop)
    (f : QualifiedNCR Actual Pos Independent Experience Derives Preserves) :
    ¬ (∀ r, Actual r → ¬ Independent r) := by
  intro universal
  obtain ⟨r, _, actual, _, independent, _, _, _⟩ := f
  exact universal r actual independent

end C2Audit

#print axioms C2Audit.bareDenialNoFile
#print axioms C2Audit.experienceMediatedJudgmentNotOnticResult
#print axioms C2Audit.noEligibleExternalFile
#print axioms C2Audit.noIndependentRival
#print axioms C2Audit.silentSupportAllowed
#print axioms C2Audit.ncrFalsifiesUniversal


/-! ## C2_Qualification_Derivation.lean -/


/- Appendix C1/C2, pp. 74–75, and Q13, p. 88.
   Separate an arbitrary narrow reading, its expansion, closure after
   re-audit, consciousness-qualification after re-audit, and ontic kind.
   “Strong” below means absolute exteriority even after qualifying
   re-audit, not mere distinct type or lack of current feeling. -/
namespace C2Derived
abbrev Ledger (R : Type) := R → Prop
variable {R : Type}

def Extends (initial candidate : Ledger R) : Prop :=
  ∀ r, initial r → candidate r

def Closed (Maker : R → R → Prop) (g : Ledger R) : Prop :=
  ∀ r h, g r → Maker h r → g h

structure Review (initial : Ledger R) (Maker : R → R → Prop)
    (Conscious : Ledger R → Prop) (g : Ledger R) : Prop where
  expands : Extends initial g
  covers : Closed Maker g
  requalified : Conscious g

def StrongClaim (initial : Ledger R) (Maker : R → R → Prop)
    (Conscious : Ledger R → Prop) (r : R) : Prop :=
  ∃ h, Maker h r ∧ ∀ g, Review initial Maker Conscious g → ¬ g h

-- First C1 step: a real maker omitted from the narrow ledger
-- demonstrates incompleteness, not its intrinsic type.
theorem omissionDefeatsCompleteness (g : Ledger R) (Maker : R → R → Prop)
    (r h : R) (present : g r) (constitutes : Maker h r) (omitted : ¬ g h) :
    ¬ Closed Maker g :=
  fun closed => omitted (closed r h present constitutes)

-- Construct an expansion instead of assuming that the original ledger
-- already has all makers. Membership is indexed by a finite maker path.
inductive Reach (initial : Ledger R) (Maker : R → R → Prop) : R → Prop where
  | seed {r} : initial r → Reach initial Maker r
  | add {r h} : Reach initial Maker r → Maker h r → Reach initial Maker h

theorem reachIsClosed (initial : Ledger R) (Maker : R → R → Prop) :
    Extends initial (Reach initial Maker) ∧ Closed Maker (Reach initial Maker) :=
  ⟨fun _ hr => Reach.seed hr, fun _ _ hr hm => Reach.add hr hm⟩

theorem reachIsLeast (initial g : Ledger R) (Maker : R → R → Prop)
    (includes : Extends initial g) (closed : Closed Maker g)
    (r : R) (hr : Reach initial Maker r) : g r := by
  induction hr with
  | seed h => exact includes _ h
  | add _ hm ih => exact closed _ _ ih hm

-- Derive the exact previous input: for the same constitutive maker and
-- the same successfully requalified ledger, the strong rival owes an
-- outside witness. This is elimination of its two positive commitments.
theorem deriveExternalCertificate (initial g : Ledger R) (Maker : R → R → Prop)
    (Conscious : Ledger R → Prop) (r : R)
    (strong : StrongClaim initial Maker Conscious r)
    (review : Review initial Maker Conscious g) :
    ∃ h, Maker h r ∧ ¬ g h := by
  obtain ⟨h, hm, ho⟩ := strong
  exact ⟨h, hm, ho g review⟩

theorem noStrongAlienAfterReview (initial g : Ledger R) (Maker : R → R → Prop)
    (Conscious : Ledger R → Prop) (r : R) (registered : initial r)
    (review : Review initial Maker Conscious g) :
    ¬ StrongClaim initial Maker Conscious r := by
  intro rival
  obtain ⟨h, hm, ho⟩ := deriveExternalCertificate initial g Maker Conscious r rival review
  exact ho (review.covers r h (review.expands r registered) hm)

-- reachIsClosed proves closure under makers. This theorem takes Conscious as an arbitrary predicate,
-- so qualification supplies its value on the canonical expansion.
theorem noStrongAlienFromCanonicalExpansion (initial : Ledger R)
    (Maker : R → R → Prop) (Conscious : Ledger R → Prop)
    (qualification : Conscious (Reach initial Maker)) :
    ∀ r, initial r → ¬ StrongClaim initial Maker Conscious r := by
  obtain ⟨expands, covers⟩ := reachIsClosed initial Maker
  intro r present
  exact noStrongAlienAfterReview initial _ Maker Conscious r present
    ⟨expands, covers, qualification⟩

-- A new ledger can fix exteriority without forcing every registered
-- thing to have the same role or type. Weak Difference is not StrongClaim.
def Seed (r : Bool) : Prop := r = true
def Maker01 (h r : Bool) : Prop := h = false ∧ r = true
def DistinguishedKind (r : Bool) : Prop := r = false

theorem distinctKindStillOccursInside :
    ¬ Seed false ∧ Reach Seed Maker01 false ∧ DistinguishedKind false := by
  refine ⟨?_, Reach.add (Reach.seed (r := true) rfl) ⟨rfl, rfl⟩, rfl⟩
  intro h
  cases h

end C2Derived

#print axioms C2Derived.omissionDefeatsCompleteness
#print axioms C2Derived.reachIsClosed
#print axioms C2Derived.reachIsLeast
#print axioms C2Derived.deriveExternalCertificate
#print axioms C2Derived.noStrongAlienAfterReview
#print axioms C2Derived.noStrongAlienFromCanonicalExpansion
#print axioms C2Derived.distinctKindStillOccursInside


/-! ## SICI_Integrated_Audit.lean -/


/- Appendix pp. 33, 37, 74–75, 81, 88. Here siciEndToEnd combines SICI-1A/B in an abstract interface.
   Vocabulary supplies separate fields for conscious-ground qualification and ontic belonging. BookInputs
   connects those fields. The later ExperienceCriteria.Direct.fromExperienceDirect uses the constitutive
   definitions directly and takes no BookInputs argument. -/
namespace SICIIntegrated
abbrev Ledger (R : Type) := R → Prop

structure Vocabulary (R E : Type) where
  experience : E → Prop
  actualRoot : R → Prop
  realityQualified : R → Prop
  accountsForSpecificExperience : R → E → Prop
  intrinsicMaker : R → R → Prop
  manifestability : Ledger R → Prop
  experienciability : Ledger R → Prop
  qualitativeCapacity : Ledger R → Prop
  onticInternal : Ledger R → R → Prop
  independentAlien : Ledger R → R → Prop
  feelsNow : R → Prop

variable {R E : Type}

def APTR (v : Vocabulary R E) (g : Ledger R) : Prop :=
  (∃ e, v.experience e) ∧
  ∀ e, v.experience e → ∃ r, g r ∧ v.accountsForSpecificExperience r e

def ConsciousGround (v : Vocabulary R E) (g : Ledger R) : Prop :=
  v.manifestability g ∧ v.experienciability g ∧ v.qualitativeCapacity g

def FullResponsibility (v : Vocabulary R E) (g : Ledger R) (r : R) : Prop :=
  ∀ h, v.intrinsicMaker h r → g h

def ExternalFile (v : Vocabulary R E) (g : Ledger R) (r : R) : Prop :=
  ∃ h, v.intrinsicMaker h r ∧ ¬ g h

structure Complete (v : Vocabulary R E) (g : Ledger R) : Prop where
  experienceCoverage : ∀ e, v.experience e → ∃ r, g r ∧ v.accountsForSpecificExperience r e
  qualifiedCoverage : ∀ r, v.realityQualified r → g r
  closure : ∀ r, g r → FullResponsibility v g r

-- In this vocabulary semanticAdequacy connects Source and APTR to the three ground qualifications.
-- The last two fields relate onticInternal and independentAlien to an outside maker.
structure BookInputs (v : Vocabulary R E) (g : Ledger R) (Source : Prop) : Prop where
  semanticSource : Source
  semanticAdequacy : Source → APTR v g →
    v.manifestability g ∧ v.experienciability g ∧ v.qualitativeCapacity g
  rootQualification : ∀ r, v.actualRoot r → v.realityQualified r
  c1 : ∀ r, ConsciousGround v g → g r → ¬ v.onticInternal g r → ExternalFile v g r
  c2 : ∀ r, ConsciousGround v g → v.actualRoot r → v.independentAlien g r → ExternalFile v g r

theorem aptrFromExperience (v : Vocabulary R E) (g : Ledger R)
    (full : Complete v g) (occurs : ∃ e, v.experience e) : APTR v g :=
  ⟨occurs, full.experienceCoverage⟩

theorem bcsr (v : Vocabulary R E) (g : Ledger R) (Source : Prop)
    (book : BookInputs v g Source) (aptr : APTR v g) : ConsciousGround v g :=
  book.semanticAdequacy book.semanticSource aptr

theorem noExternalFile (v : Vocabulary R E) (g : Ledger R) (r : R)
    (full : FullResponsibility v g r) : ¬ ExternalFile v g r := by
  rintro ⟨h, maker, absent⟩
  exact absent (full h maker)

theorem orc (v : Vocabulary R E) (g : Ledger R) (Source : Prop)
    (book : BookInputs v g Source) (ground : ConsciousGround v g)
    (r : R) (reg : g r) (full : FullResponsibility v g r) :
    v.onticInternal g r := by
  classical
  exact Classical.byContradiction (fun nonInternal =>
    noExternalFile v g r full (book.c1 r ground reg nonInternal))

theorem noAlien (v : Vocabulary R E) (g : Ledger R) (Source : Prop)
    (book : BookInputs v g Source) (ground : ConsciousGround v g)
    (r : R) (actual : v.actualRoot r) (full : FullResponsibility v g r) :
    ¬ v.independentAlien g r :=
  fun alien => noExternalFile v g r full (book.c2 r ground actual alien)

theorem siciEndToEnd (v : Vocabulary R E) (g : Ledger R) (Source : Prop)
    (occurs : ∃ e, v.experience e) (full : Complete v g) (book : BookInputs v g Source) :
    ConsciousGround v g ∧
    ∀ r, v.actualRoot r → v.onticInternal g r ∧ ¬ v.independentAlien g r := by
  have ground := bcsr v g Source book (aptrFromExperience v g full occurs)
  refine ⟨ground, ?_⟩
  intro r actual
  have reg : g r := full.qualifiedCoverage r (book.rootQualification r actual)
  have pays := full.closure r reg
  exact ⟨orc v g Source book ground r reg pays, noAlien v g Source book ground r actual pays⟩

-- Integrate the prior C2 expansion test without assuming that any
-- unreviewed expansion is already conscious. The relevant extensions
-- must actually satisfy both Complete and ConsciousGround.
def Reviewed (v : Vocabulary R E) (initial g : Ledger R) : Prop :=
  (∀ r, initial r → g r) ∧ Complete v g ∧ ConsciousGround v g

def PersistentExternal (v : Vocabulary R E) (initial : Ledger R) (r : R) : Prop :=
  ∃ h, v.intrinsicMaker h r ∧ ∀ g, Reviewed v initial g → ¬ g h

theorem reviewedExternalFile (v : Vocabulary R E) (initial g : Ledger R)
    (r : R) (review : Reviewed v initial g)
    (persistent : PersistentExternal v initial r) : ExternalFile v g r := by
  obtain ⟨h, maker, stillOutside⟩ := persistent
  exact ⟨h, maker, stillOutside g review⟩

-- C2 now receives only the book's interpretation of absolute independence
-- across eligible re-audits; the old immediate same-ledger file is derived.
theorem siciWithReAudit (v : Vocabulary R E) (initial g : Ledger R) (Source : Prop)
    (occurs : ∃ e, v.experience e) (full : Complete v g)
    (expands : ∀ r, initial r → g r)
    (source : Source)
    (qualify : Source → APTR v g → ConsciousGround v g)
    (actualQual : ∀ r, v.actualRoot r → v.realityQualified r)
    (c1 : ∀ r, ConsciousGround v g → g r → ¬ v.onticInternal g r → ExternalFile v g r)
    (readIndependence : ∀ r, v.actualRoot r → v.independentAlien g r →
      PersistentExternal v initial r) :
    ConsciousGround v g ∧
    ∀ r, v.actualRoot r → v.onticInternal g r ∧ ¬ v.independentAlien g r := by
  apply siciEndToEnd v g Source occurs full
  refine ⟨source, qualify, actualQual, c1, ?_⟩
  intro r ground actual alien
  exact reviewedExternalFile v initial g r ⟨expands, full, ground⟩
    (readIndependence r actual alien)

def SilentModel : Vocabulary Bool Unit where
  experience := fun _ => True
  actualRoot := fun _ => True
  realityQualified := fun _ => True
  accountsForSpecificExperience := fun r _ => r = true
  intrinsicMaker := fun h r => h = r
  manifestability := fun g => g true
  experienciability := fun g => g true
  qualitativeCapacity := fun g => g true
  onticInternal := fun g r => g r
  independentAlien := fun _ _ => False
  feelsNow := fun r => r = true

def allRegistered : Ledger Bool := fun _ => True

theorem silentModelInputs :
    Complete SilentModel allRegistered ∧ BookInputs SilentModel allRegistered True := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨True.intro, ?_, ?_, ?_, ?_⟩⟩
  · intro _ _; exact ⟨true, True.intro, rfl⟩
  · intro _ _; exact True.intro
  · intro _ _ _ _; exact True.intro
  · intro _ _; exact ⟨True.intro, True.intro, True.intro⟩
  · intro _ _; exact True.intro
  · intro _ _ reg deny; exact False.elim (deny reg)
  · intro _ _ _ alien; exact False.elim alien

theorem silentRootWithSICI :
    (ConsciousGround SilentModel allRegistered ∧
      ∀ r, SilentModel.actualRoot r →
        SilentModel.onticInternal allRegistered r ∧ ¬ SilentModel.independentAlien allRegistered r) ∧
    ∃ r, SilentModel.actualRoot r ∧ ¬ SilentModel.feelsNow r := by
  refine ⟨siciEndToEnd SilentModel allRegistered True ⟨(), True.intro⟩
    silentModelInputs.1 silentModelInputs.2, ⟨false, True.intro, ?_⟩⟩
  intro h
  cases h

end SICIIntegrated
#print axioms SICIIntegrated.aptrFromExperience
#print axioms SICIIntegrated.bcsr
#print axioms SICIIntegrated.noExternalFile
#print axioms SICIIntegrated.orc
#print axioms SICIIntegrated.noAlien
#print axioms SICIIntegrated.siciEndToEnd
#print axioms SICIIntegrated.silentModelInputs
#print axioms SICIIntegrated.silentRootWithSICI

#print axioms SICIIntegrated.reviewedExternalFile
#print axioms SICIIntegrated.siciWithReAudit


/-! ## Absolute_Explanation_NoGo.lean -/


/- EAFR-NG and its cross-scope reading (appendix pp. 141–142),
   CSEC (p. 77), two cases (p. 14).  “Absolute” here is not merely
   that the cause can exist without this episode. Trace means a real
   difference or relation indexed to the explainer, not necessarily
   a measurement, a verbal report, or a presently detected trace. -/
namespace ExplanationAudit

variable {S X E T : Type}
def Traceless (Trace : S → T → X → Prop) (s : S) (x : X) : Prop :=
  ¬ ∃ t, Trace s t x

def Absolute (Adm : S → Prop) (Trace : S → T → X → Prop) (x : X) : Prop :=
  ∀ s, Adm s → Traceless Trace s x

def QualifiedExplanation (Trace : S → T → X → Prop)
    (Explains Difference : S → X → E → Prop) (s : S) (x : X) (e : E) : Prop :=
  ∃ t, Trace s t x ∧ Explains s x e ∧ Difference s x e

-- Exact trace portion of EAFR-NG, formulated independently of ontology.
theorem eafr (Trace : S → T → X → Prop)
    (Explains Difference : S → X → E → Prop) (s : S) (x : X) (e : E)
    (outside : Traceless Trace s x) :
    ¬ QualifiedExplanation Trace Explains Difference s x e := by
  rintro ⟨t, trace, _, _⟩
  exact outside ⟨t, trace⟩

theorem crossScope (Adm : S → Prop) (Trace : S → T → X → Prop)
    (Explains Difference : S → X → E → Prop) (x : X)
    (outside : Absolute Adm Trace x) :
    ¬ ∃ s e, Adm s ∧ QualifiedExplanation Trace Explains Difference s x e := by
  rintro ⟨s, e, adm, explains⟩
  exact eafr Trace Explains Difference s x e (outside s adm) explains

-- Explanation is independently given here, not defined as trace-bearing.
-- The two actual-adequacy obligations are explicit, so the exclusion
-- does not rest on inserting 'not absolute' into the definition.
theorem nonRedundantExplanationNotAbsolute (Adm : S → Prop)
    (Trace : S → T → X → Prop) (Adequate Difference : S → X → E → Prop)
    (explanationPays : ∀ s x e, Adequate s x e → Difference s x e)
    (differenceLeaves : ∀ s x e, Difference s x e → ∃ t, Trace s t x)
    (s : S) (x : X) (e : E) (adm : Adm s) (ok : Adequate s x e) :
    ¬ Absolute Adm Trace x :=
  fun outside => outside s adm (differenceLeaves s x e (explanationPays s x e ok))

-- Preserve both the fact of experience and its qualitative specificity.
-- A report-only account is not addressed by this strong theorem.
theorem faithfulPhenomenalExplanationNotAbsolute (Adm : S → Prop)
    (Trace : S → T → X → Prop)
    (DerivesExperience PreservesFeel Difference : S → X → E → Prop)
    (togetherPay : ∀ s x e, DerivesExperience s x e →
      PreservesFeel s x e → Difference s x e)
    (leaves : ∀ s x e, Difference s x e → ∃ t, Trace s t x)
    (s : S) (x : X) (e : E) (adm : Adm s)
    (occurrence : DerivesExperience s x e) (specificity : PreservesFeel s x e) :
    ¬ Absolute Adm Trace x :=
  nonRedundantExplanationNotAbsolute Adm Trace
    (fun a b c => DerivesExperience a b c ∧ PreservesFeel a b c)
    Difference (fun a b c h => togetherPay a b c h.1 h.2) leaves
    s x e adm ⟨occurrence, specificity⟩

-- CSEC/complete ledger is a different claim from trace detection.
theorem relevantBasisNotOutsideCompleteLedger (Included : S → X → Prop)
    (Adequate Difference : S → X → E → Prop)
    (explanationPays : ∀ s x e, Adequate s x e → Difference s x e)
    (complete : ∀ s x e, Difference s x e → Included s x)
    (s : S) (x : X) (e : E) (ok : Adequate s x e) :
    Included s x :=
  complete s x e (explanationPays s x e ok)

theorem unobservedTraceCanBeReal :
    ∃ Trace Observed : Unit → Prop, (∃ t, Trace t) ∧ ¬ (∃ t, Observed t) :=
  ⟨fun _ => True, fun _ => False, ⟨(), True.intro⟩, fun ⟨_, h⟩ => h⟩

-- Two situations: candidate is present in both. The target only occurs
-- in one; there is a real explanatory relation in that situation.
-- Not requiring this episode to exist is weaker than absolute exteriority.
theorem weakIndependenceCompatible :
    ∃ (ExistsIn Episode : Bool → Prop) (ExplainsHere : Bool → Prop),
      (∀ s, ExistsIn s) ∧ (∃ s, ExistsIn s ∧ ¬ Episode s) ∧
      (∃ s, Episode s ∧ ExplainsHere s) :=
  ⟨fun _ => True, fun s => s = true, fun s => s = true,
    (fun _ => True.intro), ⟨false, True.intro, by decide⟩, ⟨true, rfl, rfl⟩⟩

end ExplanationAudit
#print axioms ExplanationAudit.eafr
#print axioms ExplanationAudit.crossScope
#print axioms ExplanationAudit.nonRedundantExplanationNotAbsolute
#print axioms ExplanationAudit.faithfulPhenomenalExplanationNotAbsolute
#print axioms ExplanationAudit.relevantBasisNotOutsideCompleteLedger
#print axioms ExplanationAudit.unobservedTraceCanBeReal
#print axioms ExplanationAudit.weakIndependenceCompatible


/-! ## SICI_Witnessed_Criteria.lean -/


/- Witness-level reconstruction of the three semantic roles on pp. 39,
   74–75, 88, 575. The original text treats the qualifying bridge
   separately; this section offers an explicit reconstruction, not
   a verbatim statement of a separate lemma in the book. -/
namespace SICIIntegrated.Witnessed
variable {R E K : Type}

structure Roles (R E K : Type) where
  manifests : R → E → Prop
  makesExperienceAvailable : R → E → Prop
  preservesQuality : R → E → K → Prop

-- A capacity as witnessed in this explanatory profile is not identical
-- to "every member currently feels". One demonstrated occurrence suffices
-- to witness the corresponding capacity, not its unlimited reach.
def typedVocabulary (base : Vocabulary R E) (quality : E → K)
    (w : Roles R E K) : Vocabulary R E :=
  { base with
    manifestability := fun g => ∃ r e, g r ∧ base.experience e ∧ w.manifests r e
    experienciability := fun g =>
      ∃ r e, g r ∧ base.experience e ∧ w.makesExperienceAvailable r e
    qualitativeCapacity := fun g =>
      ∃ r e, g r ∧ base.experience e ∧ w.preservesQuality r e (quality e) }

-- Remaining local interpretation: a satisfactory constitutive account
-- is about the actual experience and its exact phenomenal character.
-- This is stronger than "the ledger mentions it" or "it predicts a report".
structure ConstitutiveReading (v : Vocabulary R E) (quality : E → K)
    (w : Roles R E K) (Source : Prop) : Prop where
  experienceFaithful : Source → ∀ r e, v.experience e →
    v.accountsForSpecificExperience r e → w.makesExperienceAvailable r e
  occurrenceIsManifest : ∀ r e, v.experience e →
    w.makesExperienceAvailable r e → w.manifests r e
  specificCharacterFaithful : Source → ∀ r e, v.experience e →
    v.accountsForSpecificExperience r e → w.preservesQuality r e (quality e)

theorem commonWitness (base : Vocabulary R E) (quality : E → K)
    (w : Roles R E K) (g : Ledger R) (Source : Prop) (source : Source)
    (reading : ConstitutiveReading base quality w Source)
    (aptr : APTR (typedVocabulary base quality w) g) :
    ∃ r e, g r ∧ base.experience e ∧ w.manifests r e ∧
      w.makesExperienceAvailable r e ∧ w.preservesQuality r e (quality e) := by
  obtain ⟨⟨e, actual⟩, coverage⟩ := aptr
  obtain ⟨r, entry, accounts⟩ := coverage e actual
  have he := reading.experienceFaithful source r e actual accounts
  exact ⟨r, e, entry, actual, reading.occurrenceIsManifest r e actual he, he,
    reading.specificCharacterFaithful source r e actual accounts⟩

theorem semanticAdequacyDerived (base : Vocabulary R E) (quality : E → K)
    (w : Roles R E K) (g : Ledger R) (Source : Prop) (source : Source)
    (reading : ConstitutiveReading base quality w Source)
    (aptr : APTR (typedVocabulary base quality w) g) :
    ConsciousGround (typedVocabulary base quality w) g := by
  obtain ⟨r, e, entry, actual, manifest, experience, feel⟩ :=
    commonWitness base quality w g Source source reading aptr
  exact ⟨⟨r,e,entry,actual,manifest⟩, ⟨r,e,entry,actual,experience⟩,
    ⟨r,e,entry,actual,feel⟩⟩

-- Reconnect the original integrated statement without taking the
-- previous aggregate semanticAdequacy as an input.
theorem siciWithWitnessedBCSR (base : Vocabulary R E) (quality : E → K)
    (w : Roles R E K) (g : Ledger R) (Source : Prop) (source : Source)
    (occurs : ∃ e, base.experience e)
    (complete : Complete (typedVocabulary base quality w) g)
    (reading : ConstitutiveReading base quality w Source)
    (actualQual : ∀ r, base.actualRoot r → base.realityQualified r)
    (c1 : ∀ r, ConsciousGround (typedVocabulary base quality w) g → g r →
      ¬ base.onticInternal g r → ExternalFile base g r)
    (c2 : ∀ r, ConsciousGround (typedVocabulary base quality w) g → base.actualRoot r →
      base.independentAlien g r → ExternalFile base g r) :
    ConsciousGround (typedVocabulary base quality w) g ∧
    ∀ r, base.actualRoot r → base.onticInternal g r ∧ ¬ base.independentAlien g r := by
  exact siciEndToEnd (typedVocabulary base quality w) g Source occurs complete
    ⟨source, (fun hs ha => semanticAdequacyDerived base quality w g Source hs reading ha),
      actualQual, c1, c2⟩

-- Counting a behavioral report as occurrence does not itself supply
-- a faithful witness of the episode's phenomenal character.
theorem reportAloneNotQuality :
    ∃ Report KeepsQuality : Unit → Prop,
      (∃ r, Report r) ∧ ¬ (∃ r, KeepsQuality r) :=
  ⟨fun _ => True, fun _ => False, ⟨(),True.intro⟩, (fun ⟨_, h⟩ => h)⟩

end SICIIntegrated.Witnessed
#print axioms SICIIntegrated.Witnessed.commonWitness
#print axioms SICIIntegrated.Witnessed.semanticAdequacyDerived
#print axioms SICIIntegrated.Witnessed.siciWithWitnessedBCSR
#print axioms SICIIntegrated.Witnessed.reportAloneNotQuality


/-! ## Absolute_Independence_Scope.lean -/


/- Scope audit for appendix pp. 14, 75, 77, 141–142.
   An explanatory relation, membership in a qualified complete
   ledger, and dependence of existence on a particular episode are
   kept distinct. "Trace" is a real tie, not necessarily detected. -/
namespace IndependenceScope
variable {S X E : Type}

def OneWay (Depends : S → E → X → Prop)
    (BackDepends : S → X → E → Prop) (s : S) (e : E) (x : X) : Prop :=
  Depends s e x ∧ ¬ BackDepends s x e

def AbsolutelyUnrelated (Qualified : S → Prop) (Tie : S → X → E → Prop)
    (x : X) : Prop :=
  ∀ s e, Qualified s → ¬ Tie s x e

def AlwaysOutside (Reviewed : S → Prop) (Includes : S → X → Prop) (x : X) : Prop :=
  ∀ s, Reviewed s → ¬ Includes s x

-- Exclusion is quantified over eligible scopes, not just the one
-- experimental report, narrowly chosen model, or current inventory.
theorem realTieRefutesAbsolute (Qualified : S → Prop) (Tie : S → X → E → Prop)
    (s : S) (x : X) (e : E) (scope : Qualified s) (tie : Tie s x e) :
    ¬ AbsolutelyUnrelated Qualified Tie x :=
  fun outside => outside s e scope tie

theorem fromPhenomenalAccount (Qualified : S → Prop)
    (OccursAsExplained PreservesCharacter Tie : S → X → E → Prop)
    (constitutive : ∀ s x e, OccursAsExplained s x e → PreservesCharacter s x e → Tie s x e)
    (s : S) (x : X) (e : E) (scope : Qualified s)
    (occurrence : OccursAsExplained s x e) (character : PreservesCharacter s x e) :
    ¬ AbsolutelyUnrelated Qualified Tie x :=
  realTieRefutesAbsolute Qualified Tie s x e scope (constitutive s x e occurrence character)

-- CSEC route: defeat *ledger* exteriority via inclusion in a qualifying
-- complete ledger. This is not inferred from the word 'true' alone.
theorem tieRequiresInclusion (Reviewed : S → Prop) (Includes : S → X → Prop)
    (Tie : S → X → E → Prop)
    (closure : ∀ s x e, Reviewed s → Tie s x e → Includes s x)
    (s : S) (x : X) (e : E) (review : Reviewed s) (tie : Tie s x e) :
    ¬ AlwaysOutside Reviewed Includes x :=
  fun outside => outside s review (closure s x e review tie)

section Toy
-- Paired situations: the same basis exists in both, but the episode only
-- in true. In that situation dependence runs from the episode to the
-- basis, not the other way round. The basis need not feel now.
def ExistsBasis (_ : Bool) (_ : Unit) : Prop := True
def Episode (s : Bool) (_ : Unit) : Prop := s = true
def Forward (s : Bool) (_e _x : Unit) : Prop := s = true
def Backward (_ : Bool) (_x _e : Unit) : Prop := False
def Tie (s : Bool) (_x _e : Unit) : Prop := s = true
def Reviewed (_ : Bool) : Prop := True
def Included (s : Bool) (_ : Unit) : Prop := s = true
def Observed (_ : Bool) (_x _e : Unit) : Prop := False
def FeelsNow (_ : Bool) (_ : Unit) : Prop := False

theorem episodeIndependentButNotAbsolutelyUnrelated :
    (∀ s, ExistsBasis s ()) ∧ (∃ s, ExistsBasis s () ∧ ¬ Episode s ()) ∧
    OneWay Forward Backward true () () ∧ ¬ FeelsNow true () ∧
    ¬ AbsolutelyUnrelated Reviewed Tie () := by
  refine ⟨(fun _ => True.intro), ⟨false, True.intro, ?_⟩,
    ⟨rfl, fun h => h⟩, (fun h => h), ?_⟩
  · intro h
    cases h
  · exact realTieRefutesAbsolute Reviewed Tie true () () True.intro rfl

theorem aNarrowOmissionDoesNotMakeAlwaysOutside :
    ¬ Included false () ∧ ¬ AlwaysOutside Reviewed Included () := by
  refine ⟨?_, ?_⟩
  · intro h
    cases h
  · exact tieRequiresInclusion Reviewed Included Tie (fun _ _ _ _ h => h)
      true () () True.intro rfl

theorem notDetectedDoesNotMakeUnrelated :
    (∀ s, ¬ Observed s () ()) ∧ ¬ AbsolutelyUnrelated Reviewed Tie () :=
  ⟨(fun _ h => h), realTieRefutesAbsolute Reviewed Tie true () () True.intro rfl⟩

end Toy
end IndependenceScope
#print axioms IndependenceScope.realTieRefutesAbsolute
#print axioms IndependenceScope.fromPhenomenalAccount
#print axioms IndependenceScope.tieRequiresInclusion
#print axioms IndependenceScope.episodeIndependentButNotAbsolutelyUnrelated
#print axioms IndependenceScope.aNarrowOmissionDoesNotMakeAlwaysOutside
#print axioms IndependenceScope.notDetectedDoesNotMakeUnrelated


/-! ## Occurrence with independently assigned ontic predicates (Experience_Only_Audit.lean) -/


/- This model has separately assignable fields for ontic internality (`internal`) and independent
   alien kind (`alien`). The countermodel for `bareExperienceDoesNotEntail` keeps the occurrence
   facts fixed and varies these fields to test whether occurrence determines this classification.
   The later `ExperienceCriteria.Direct.fromExperienceDirect` defines internality through experiential
   criteria, constitutive paths and inclusion. Compare the definitions of the predicates when
   comparing the two readings of SICI. -/
namespace ExperienceOnly

structure Model where
  Root : Type
  Episode : Type
  occurs : Episode → Prop
  actualRoot : Root → Prop
  registered : Root → Prop
  accounts : Root → Episode → Prop
  maker : Root → Root → Prop
  internal : Root → Prop
  alien : Root → Prop

def ExperienceFact (m : Model) : Prop := ∃ e, m.occurs e

def Covered (m : Model) : Prop :=
  (∀ e, m.occurs e → ∃ r, m.registered r ∧ m.accounts r e) ∧
  (∀ r, m.actualRoot r → m.registered r) ∧
  (∀ r h, m.registered r → m.maker h r → m.registered h)

def SICI (m : Model) : Prop :=
  ∀ r, m.actualRoot r → m.internal r ∧ ¬ m.alien r

-- Preserve all occurrences and their ledger accounting. Vary only the
-- disputed independent ontic predicates. False/true code two roots.
def shared (internal alien : Bool → Prop) : Model where
  Root := Bool
  Episode := Unit
  occurs := fun _ => True
  actualRoot := fun _ => True
  registered := fun _ => True
  accounts := fun r _ => r = true
  maker := fun h r => h = r
  internal := internal
  alien := alien

def mono : Model := shared (fun _ => True) (fun _ => False)
def other : Model := shared (fun r => r = true) (fun r => r = false)

theorem sameFactsForBoth (i a : Bool → Prop) :
    ExperienceFact (shared i a) ∧ Covered (shared i a) :=
  ⟨⟨(), True.intro⟩, (fun _ _ => ⟨true, True.intro, rfl⟩),
    (fun _ _ => True.intro), (fun _ _ _ _ => True.intro)⟩

theorem monoSICI : SICI mono :=
  fun _ _ => ⟨True.intro, fun h => h⟩

theorem otherFailsSICI : ¬ SICI other := by
  intro all
  exact (all false True.intro).2 rfl

theorem bareExperienceDoesNotEntail :
    ¬ (∀ m : Model, ExperienceFact m → SICI m) :=
  fun h => otherFailsSICI (h other (sameFactsForBoth _ _).1)

theorem bareExperienceDoesNotDisprove :
    ¬ (∀ m : Model, ExperienceFact m → ¬ SICI m) :=
  fun h => h mono (sameFactsForBoth _ _).1 monoSICI

theorem evenFullInventoryDoesNotEntail :
    ¬ (∀ m : Model, ExperienceFact m → Covered m → SICI m) :=
  fun h => otherFailsSICI (h other (sameFactsForBoth _ _).1 (sameFactsForBoth _ _).2)

-- Defining a restricted domain of manifestations gives a true theorem.
-- It does not identify the unrestricted domain of actual roots with it.
def ExperiencedRoot (m : Model) (r : m.Root) : Prop :=
  ∃ e, m.occurs e ∧ m.accounts r e

theorem experienceGivesExperiencedDomain (m : Model)
    (fact : ExperienceFact m) (cover : Covered m) :
    ∃ r, m.registered r ∧ ExperiencedRoot m r := by
  obtain ⟨e, actual⟩ := fact
  obtain ⟨r, reg, accounts⟩ := cover.1 e actual
  exact ⟨r, reg, e, actual, accounts⟩

-- Falsify the unlicensed step from a nonempty experienced domain
-- to every actual root being in that domain.
theorem notEveryRootIsExperiencedHere :
    ∃ r, other.actualRoot r ∧ ¬ ExperiencedRoot other r := by
  refine ⟨false, True.intro, ?_⟩
  rintro ⟨_, _, eq⟩
  cases eq

-- Phenomenal and other structural coordinates can vary separately
-- in a formal toy record; this is not a positive certificate of a
-- metaphysically independent kind.
def observedQuality (w : Bool × Bool) : Bool := w.1
def structuralEffect (w : Bool × Bool) : Bool := w.2
theorem samePhenomenalDifferentStructural :
    observedQuality (true, false) = observedQuality (true, true) ∧
    structuralEffect (true, false) ≠ structuralEffect (true, true) := by
  exact ⟨rfl, by decide⟩

-- This formalizes the narrower reflective move: each actually experienced
-- episode, including any denial insofar as it is experienced, supplies
-- an occurrence. It says nothing about the truth of its propositional content.
def Presented (m : Model) := { e : m.Episode // m.occurs e }

theorem presentedNonemptyIffExperience (m : Model) :
    Nonempty (Presented m) ↔ ExperienceFact m := by
  constructor
  · rintro ⟨⟨e, he⟩⟩
    exact ⟨e, he⟩
  · rintro ⟨e, he⟩
    exact ⟨⟨e, he⟩⟩

theorem denialContentDoesNotEraseItsOccurrence (m : Model)
    (d : Presented m) (ContentOfDenial : Prop) (_denial : ¬ ContentOfDenial) :
    ExperienceFact m :=
  ⟨d.val, d.property⟩

end ExperienceOnly
#print axioms ExperienceOnly.sameFactsForBoth
#print axioms ExperienceOnly.monoSICI
#print axioms ExperienceOnly.otherFailsSICI
#print axioms ExperienceOnly.bareExperienceDoesNotEntail
#print axioms ExperienceOnly.bareExperienceDoesNotDisprove
#print axioms ExperienceOnly.evenFullInventoryDoesNotEntail
#print axioms ExperienceOnly.experienceGivesExperiencedDomain
#print axioms ExperienceOnly.notEveryRootIsExperiencedHere
#print axioms ExperienceOnly.samePhenomenalDifferentStructural

#print axioms ExperienceOnly.presentedNonemptyIffExperience
#print axioms ExperienceOnly.denialContentDoesNotEraseItsOccurrence


/-! ## Experience_To_Criteria_Proof.lean -/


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

-- This theorem transfers the conclusion to another vocabulary. The internalReading and alienReading
-- premises state the semantic connections required for that transfer.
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


/-! ## Law_And_Qualitative_Specificity.lean -/


/- Main text pp. 169–173, appendix pp. 77, 240–244.
   Descriptive summary, qualitative determination, the ontic location
   of that commitment, and an independently qualified root are separate.
   These are scoped formal reconstructions, not empirical claims. -/
namespace LawQuality
variable {E P Q L : Type}

def Determines (profile : E → P) (feel : E → Q) : Prop :=
  ∃ f : P → Q, ∀ e, f (profile e) = feel e

def HasQualitativeCollision (profile : E → P) (feel : E → Q) : Prop :=
  ∃ a b, profile a = profile b ∧ feel a ≠ feel b

theorem sameProfileSameFeel (profile : E → P) (feel : E → Q)
    (h : Determines profile feel) (a b : E) (shared : profile a = profile b) :
    feel a = feel b := by
  obtain ⟨f, hf⟩ := h
  exact (hf a).symm.trans ((congrArg f shared).trans (hf b))

theorem collisionDefeatsDetermination (profile : E → P) (feel : E → Q)
    (h : HasQualitativeCollision profile feel) : ¬ Determines profile feel := by
  rintro determines
  obtain ⟨a,b,hp,hq⟩ := h
  exact hq (sameProfileSameFeel profile feel determines a b hp)

-- If the law is only a function of this same profile, appending it
-- cannot make any new distinction between equal profiles.
theorem summaryCannotAddSpecificity (profile : E → P) (law : P → L) (feel : E → Q)
    (h : HasQualitativeCollision profile feel) :
    ¬ Determines (fun e => (profile e, law (profile e))) feel := by
  obtain ⟨a,b,hp,hq⟩ := h
  apply collisionDefeatsDetermination _ feel
  exact ⟨a, b, congrArg (fun p => (p, law p)) hp, hq⟩

-- Exact positive criterion on realized profiles, rather than assuming
-- all conceivable profiles have a case in the data.
def RealizedProfile (profile : E → P) := { p : P // ∃ e, profile e = p }

def onRealized (profile : E → P) (e : E) : RealizedProfile profile :=
  ⟨profile e, ⟨e, rfl⟩⟩

theorem sufficientSummaryOnRealized (profile : E → P) (feel : E → Q)
    (constantOnProfile : ∀ a b, profile a = profile b → feel a = feel b) :
    Determines (onRealized profile) feel := by
  classical
  let chooseE : RealizedProfile profile → E := fun p => Classical.choose p.property
  refine ⟨fun p => feel (chooseE p), ?_⟩
  intro e
  apply constantOnProfile
  exact Classical.choose_spec (onRealized profile e).property

theorem faithfulSummaryDoesNotByItselfSpecifyKind :
    ∃ (profile feel : Bool → Bool) (IndependentRootCertificate : Prop),
      Determines profile feel ∧ ¬ IndependentRootCertificate :=
  ⟨id,id,False,⟨id,fun _ => rfl⟩,fun h => h⟩

-- The alternatives in TSLT: a complete qualitative account declares
-- where the determining commitment lives, rather than calling every
-- layer uniformly oblivious to the qualitative difference.
inductive Location where
  | fact | primitiveIdentity | law | power | nature

def Declared (Pays : Location → Prop) : Prop := ∃ t, Pays t
def Blank (Pays : Location → Prop) : Prop := ∀ t, ¬ Pays t

theorem locatedNotBlank (Pays : Location → Prop) (whereQ : Declared Pays) :
    ¬ Blank Pays := by
  rintro blank
  obtain ⟨t,h⟩ := whereQ
  exact blank t h

-- The governing-law stopping point from p.242 is consistent at the
-- level of this location interface, without independent LGP/CGP.
def PrimitiveLawOnly (p : Location) : Prop := p = .law

theorem lawCommitmentWithoutPowerOrNature :
    Declared PrimitiveLawOnly ∧ ¬ Blank PrimitiveLawOnly ∧
      ¬ PrimitiveLawOnly .power ∧ ¬ PrimitiveLawOnly .nature := by
  refine ⟨⟨.law,rfl⟩, locatedNotBlank _ ⟨.law,rfl⟩, ?_, ?_⟩
  · intro h; cases h
  · intro h; cases h

theorem downToNatureWithBridges (Pays : Location → Prop)
    (governing : Pays .law) (lgp : Pays .law → Pays .power)
    (cgp : Pays .power → Pays .nature) : Pays .nature :=
  cgp (lgp governing)

-- A summary of a profile already containing phenomenality may encode it.
-- By contrast, the following concrete ambiguous profile loses the bit.
theorem blindProfileExample :
    ¬ Determines (fun (_ : Bool) => ()) (fun x => x) := by
  apply collisionDefeatsDetermination
  exact ⟨false,true,rfl,by decide⟩

end LawQuality
#print axioms LawQuality.sameProfileSameFeel
#print axioms LawQuality.collisionDefeatsDetermination
#print axioms LawQuality.summaryCannotAddSpecificity
#print axioms LawQuality.sufficientSummaryOnRealized
#print axioms LawQuality.faithfulSummaryDoesNotByItselfSpecifyKind
#print axioms LawQuality.locatedNotBlank
#print axioms LawQuality.lawCommitmentWithoutPowerOrNature
#print axioms LawQuality.downToNatureWithBridges
#print axioms LawQuality.blindProfileExample


/-! ## ORC_Direct_Responsibility.lean -/


/- Explicit grounding-role reading of pp. 40, 75, 89.
   Membership of a root is not itself the result. The whole intrinsic
   responsibility closure lies inside the same experientially qualified
   account. No additional HomogeneousStuff or EveryRootFeels conclusion. -/
namespace ExperienceCriteria.Direct
variable {E Q R : Type}

-- seed is the zero-step path from r to itself. If r is actual, completeness ensures its inclusion.
-- Each step uses one constitutive relation.
inductive IntrinsicPath (v : Reality E Q R) (r : R) : R → Prop where
  | seed : IntrinsicPath v r r
  | step {a h} : IntrinsicPath v r a → v.responsibility h a → IntrinsicPath v r h

def OnticInternalByResponsibility (v : Reality E Q R) (l : Ledger E Q R)
    (r : R) : Prop :=
  ThreeCriteria v l ∧ ∀ h, IntrinsicPath v r h → l.includes h

def StrictAlienByResponsibility (v : Reality E Q R) (l : Ledger E Q R)
    (r : R) : Prop :=
  ∃ h, IntrinsicPath v r h ∧ ¬ l.includes h

theorem entireIntrinsicPathIncluded (v : Reality E Q R) (l : Ledger E Q R)
    (full : CompleteForSameReality v l) (r h : R)
    (actual : v.actualRoot r) (path : IntrinsicPath v r h) :
    l.includes h := by
  induction path with
  | seed => exact full.2.1 r actual
  | step _ maker ih => exact full.2.2 _ _ ih maker

-- No external predicate Internal and no internalReading input occur.
theorem directC1 (v : Reality E Q R) (l : Ledger E Q R)
    (episode : ∃ e, v.occurs e) (full : CompleteForSameReality v l)
    (r : R) (actual : v.actualRoot r) :
    OnticInternalByResponsibility v l r :=
  ⟨criteriaDerived v l episode full, fun h path =>
    entireIntrinsicPathIncluded v l full r h actual path⟩

theorem directC2 (v : Reality E Q R) (l : Ledger E Q R)
    (full : CompleteForSameReality v l) (r : R) (actual : v.actualRoot r) :
    ¬ StrictAlienByResponsibility v l r := by
  rintro ⟨h, path, unrecorded⟩
  exact unrecorded (entireIntrinsicPathIncluded v l full r h actual path)

theorem fromExperienceDirect (v : Reality E Q R) (episode : ∃ e, v.occurs e) :
    ∀ l, CompleteForSameReality v l →
      ∀ r, v.actualRoot r →
        OnticInternalByResponsibility v l r ∧ ¬ StrictAlienByResponsibility v l r :=
  fun l full r actual => ⟨directC1 v l episode full r actual, directC2 v l full r actual⟩

-- Does not erase distinctions of internal roles; and demonstrates
-- that the definition follows a nontrivial chain (false grounds true).
def demoReality : Reality Unit Unit Bool where
  occurs := fun _ => True
  feltAs := fun _ => ()
  actualRoot := fun _ => True
  responsibility := fun h r => h = false ∧ r = true

def demoLedger : Ledger Unit Unit Bool :=
  ⟨fun _ => True, fun _ => some ()⟩

theorem pathCanContainADistinctMaker :
    IntrinsicPath demoReality true false ∧ (true : Bool) ≠ false := by
  exact ⟨IntrinsicPath.step IntrinsicPath.seed ⟨rfl,rfl⟩, by decide⟩

theorem directC1DoesNotForceSameKind :
    (∀ r, OnticInternalByResponsibility demoReality demoLedger r) ∧
      (∃ distinctRole : Bool → Prop, distinctRole true ∧ ¬ distinctRole false) := by
  have full : CompleteForSameReality demoReality demoLedger :=
    ⟨fun _ _ => rfl, fun _ _ => True.intro, fun _ _ _ _ => True.intro⟩
  refine ⟨fun r => directC1 demoReality demoLedger ⟨(),True.intro⟩ full r True.intro,
    ⟨fun r => r = true, rfl, ?_⟩⟩
  intro h; cases h

end ExperienceCriteria.Direct
#print axioms ExperienceCriteria.Direct.entireIntrinsicPathIncluded
#print axioms ExperienceCriteria.Direct.directC1
#print axioms ExperienceCriteria.Direct.directC2
#print axioms ExperienceCriteria.Direct.fromExperienceDirect
#print axioms ExperienceCriteria.Direct.pathCanContainADistinctMaker
#print axioms ExperienceCriteria.Direct.directC1DoesNotForceSameKind


/-! ## Complete_Reality_Definition_Audit.lean -/


/- Operational completeness (main text p.169 and appendix p.75) means no omission relative to the
   given reality. It permits extra candidates and records for episodes that do not occur. Inclusion
   alone does not establish actuality or occurrence. faithfulLedger witnesses existence in the model. -/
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

/-!
# Consciousness and True Void

This section formalizes the role characterization in C17A of the appendix
to *A Dream That Never Happened and Continues to Burn*.
`cgtvRM` provides the abstract C1/C2 composition. The constitutive-scope
interpretation derives its terminal laws from the criterion-removal
account in R7.1–R7.2 and pp. 146–147 of the appendix. The final theorem
`FromExperience.cgtvFromExperience` combines this interpretation with the
direct constitutive-responsibility proof.

Verify the combined source with Lean 4.19.0.

    lean Dream_Complete_Audit_EN.lean
-/

namespace ConsciousnessTrueVoid

structure TerminalVocabulary (Logic Candidate Ground : Type) where
  actualSystem : Logic → Prop
  rtc : Logic → Candidate → Prop
  cert : Logic → Candidate → Prop
  exclusive : Logic → Candidate → Prop
  realityQualified : Logic → Candidate → Prop
  nontrivial : Logic → Candidate → Prop
  boundary : Logic → Candidate → Prop
  automaticImmunity : Logic → Candidate → Prop
  claimsExhaustiveIdentity : Candidate → Ground → Prop
  claimsExclusiveOwnership : Candidate → Ground → Prop
  admissibleRival : Candidate → Ground → Prop
  rootTerminalPredicate : Candidate → Ground → Prop
  positiveTerminalCommitment : Candidate → Prop
  determinateUse : Candidate → Prop
  distinguishableRole : Candidate → Prop
  objectifiable : Candidate → Prop
  nonObjectifiable : Candidate → Prop
  eligibleFinalGround : Candidate → Prop
  eligibleExclusiveOwner : Candidate → Ground → Prop

variable {Logic Candidate Ground Difference : Type}

structure CompleteRootTerminalization
    (t : TerminalVocabulary Logic Candidate Ground) (l : Logic) (f : Candidate)
    (g : Ground) : Prop where
  identity : t.claimsExhaustiveIdentity f g
  ownership : t.claimsExclusiveOwnership f g
  actual : t.actualSystem l
  qualification : DreamAudit.RQETC t.rtc t.cert t.exclusive t.realityQualified l f
  nontrivial : t.nontrivial l f

def TerminalObjectification (t : TerminalVocabulary Logic Candidate Ground)
    (l : Logic) (f : Candidate) (g : Ground) : Prop :=
  t.rtc l f ∧ t.exclusive l f ∧ t.claimsExhaustiveIdentity f g ∧ t.objectifiable f

def DeterminateTerminalOwner (t : TerminalVocabulary Logic Candidate Ground)
    (f : Candidate) (g : Ground) : Prop :=
  ∃ l, CompleteRootTerminalization t l f g ∧ t.eligibleFinalGround f

def NamedResidualFloor (t : TerminalVocabulary Logic Candidate Ground)
    (f : Candidate) (g : Ground) : Prop :=
  t.admissibleRival f g ∧ t.eligibleFinalGround f

def RootPredicateWithdrawal (t : TerminalVocabulary Logic Candidate Ground) (g : Ground) : Prop :=
  ∀ p, t.rootTerminalPredicate p g → ¬ t.eligibleExclusiveOwner p g

-- Each terminal commitment is assessed at the level of admissible submissions.
structure TerminalInputs (t : TerminalVocabulary Logic Candidate Ground)
    (QualificationDifference : Difference → Logic → Candidate → Prop) : Prop where
  qdl : ∀ l f, t.realityQualified l f → t.nontrivial l f →
    ∃ d, QualificationDifference d l f
  differenceMarksBoundary : ∀ l f d, QualificationDifference d l f → t.boundary l f
  noBoundaryImmunity : ∀ l f, t.actualSystem l → t.boundary l f → ¬ t.automaticImmunity l f
  exhaustiveExclusivePositive : ∀ f g, t.claimsExhaustiveIdentity f g →
    t.claimsExclusiveOwnership f g → t.positiveTerminalCommitment f
  rivalPositive : ∀ f g, t.admissibleRival f g → t.positiveTerminalCommitment f
  predicatePositive : ∀ p g, t.rootTerminalPredicate p g → t.positiveTerminalCommitment p
  positiveRole : ∀ f, t.positiveTerminalCommitment f → t.determinateUse f ∧ t.distinguishableRole f
  roleObjectifiable : ∀ f, t.determinateUse f → t.distinguishableRole f → t.objectifiable f
  nrfNamed : ∀ f g, (∃ l, TerminalObjectification t l f g) →
    t.objectifiable f → ¬ t.eligibleFinalGround f
  nrfRival : ∀ f g, t.admissibleRival f g → t.objectifiable f → ¬ t.eligibleFinalGround f
  nrfPredicate : ∀ p g, t.rootTerminalPredicate p g → t.objectifiable p →
    ¬ t.eligibleExclusiveOwner p g

variable {t : TerminalVocabulary Logic Candidate Ground}
variable {qualificationDifference : Difference → Logic → Candidate → Prop}

theorem pdor (inputs : TerminalInputs t qualificationDifference) (f : Candidate)
    (positive : t.positiveTerminalCommitment f) : t.objectifiable f := by
  obtain ⟨determinate, distinguishable⟩ := inputs.positiveRole f positive
  exact inputs.roleObjectifiable f determinate distinguishable

theorem sameLogicRtob (inputs : TerminalInputs t qualificationDifference)
    (l : Logic) (f : Candidate) (g : Ground) (claim : CompleteRootTerminalization t l f g) :
    (∃ d, qualificationDifference d l f) ∧
    ¬ t.automaticImmunity l f ∧ ¬ t.eligibleFinalGround f := by
  have difference := inputs.qdl l f claim.qualification.2.2.2 claim.nontrivial
  have boundary : t.boundary l f := by
    obtain ⟨d, qualified⟩ := difference
    exact inputs.differenceMarksBoundary l f d qualified
  have objectifiable := pdor inputs f
    (inputs.exhaustiveExclusivePositive f g claim.identity claim.ownership)
  have objectification : TerminalObjectification t l f g :=
    ⟨claim.qualification.1, claim.qualification.2.2.1, claim.identity, objectifiable⟩
  exact ⟨difference, inputs.noBoundaryImmunity l f claim.actual boundary,
    inputs.nrfNamed f g ⟨l, objectification⟩ objectifiable⟩

theorem noDeterminateOwner (inputs : TerminalInputs t qualificationDifference) (g : Ground) :
    ¬ ∃ f, DeterminateTerminalOwner t f g := by
  rintro ⟨f, l, claim, eligible⟩
  exact (sameLogicRtob inputs l f g claim).2.2 eligible

theorem noNamedFloor (inputs : TerminalInputs t qualificationDifference) (g : Ground) :
    ¬ ∃ f, NamedResidualFloor t f g :=
  DreamAudit.ret t.admissibleRival t.positiveTerminalCommitment t.objectifiable
    t.eligibleFinalGround inputs.rivalPositive (pdor inputs) inputs.nrfRival g

theorem rootWithdrawal (inputs : TerminalInputs t qualificationDifference) (g : Ground) :
    RootPredicateWithdrawal t g := by
  intro p submitted
  exact inputs.nrfPredicate p g submitted (pdor inputs p (inputs.predicatePositive p g submitted))

section ConsciousGround

variable {Experience : Type}

abbrev ConsciousTerminalVocabulary (Logic Candidate : Type) :=
  TerminalVocabulary Logic Candidate (SICIIntegrated.Ledger Candidate)

def NoIndependentAlienGroundCG (v : SICIIntegrated.Vocabulary Candidate Experience)
    (g : SICIIntegrated.Ledger Candidate) : Prop :=
  ¬ ∃ r, v.actualRoot r ∧ (¬ v.onticInternal g r ∨ v.independentAlien g r)

def RootTerminalProfileCG (v : SICIIntegrated.Vocabulary Candidate Experience)
    (t : ConsciousTerminalVocabulary Logic Candidate) (g : SICIIntegrated.Ledger Candidate) : Prop :=
  DreamAudit.RootTerminalProfile (NoIndependentAlienGroundCG v g)
    (¬ ∃ f, DeterminateTerminalOwner t f g)
    (¬ ∃ f, NamedResidualFloor t f g) (RootPredicateWithdrawal t g)

def NoExclusiveTerminalResidueCG (v : SICIIntegrated.Vocabulary Candidate Experience)
    (t : ConsciousTerminalVocabulary Logic Candidate) (g : SICIIntegrated.Ledger Candidate) : Prop :=
  NoIndependentAlienGroundCG v g ∧
  (¬ ∃ f, DeterminateTerminalOwner t f g) ∧ (¬ ∃ f, NamedResidualFloor t f g)

def TrueVoidCoreCG (v : SICIIntegrated.Vocabulary Candidate Experience)
    (t : ConsciousTerminalVocabulary Logic Candidate) (g : SICIIntegrated.Ledger Candidate) : Prop :=
  NoExclusiveTerminalResidueCG v t g ∧ RootPredicateWithdrawal t g

theorem rootModeRoleEquiv (v : SICIIntegrated.Vocabulary Candidate Experience)
    (t : ConsciousTerminalVocabulary Logic Candidate) (g : SICIIntegrated.Ledger Candidate) :
    RootTerminalProfileCG v t g ↔ TrueVoidCoreCG v t g :=
  DreamAudit.cgtvRoleEquiv (NoIndependentAlienGroundCG v g)
    (¬ ∃ f, DeterminateTerminalOwner t f g)
    (¬ ∃ f, NamedResidualFloor t f g) (RootPredicateWithdrawal t g)

def SilentRootH (v : SICIIntegrated.Vocabulary Candidate Experience)
    (t : ConsciousTerminalVocabulary Logic Candidate) (h : Candidate) : Prop :=
  v.actualRoot h ∧ t.nonObjectifiable h ∧ ¬ t.positiveTerminalCommitment h

theorem silentHNeutrality (v : SICIIntegrated.Vocabulary Candidate Experience)
    (t : ConsciousTerminalVocabulary Logic Candidate) (g : SICIIntegrated.Ledger Candidate)
    (inputs : TerminalInputs t qualificationDifference)
    (sici : ∀ r, v.actualRoot r → v.onticInternal g r ∧ ¬ v.independentAlien g r)
    (h : Candidate) (silent : SilentRootH v t h) :
    v.onticInternal g h ∧ ¬ v.independentAlien g h ∧
    ¬ DeterminateTerminalOwner t h g ∧ ¬ NamedResidualFloor t h g := by
  obtain ⟨internal, noAlien⟩ := sici h silent.1
  refine ⟨internal, noAlien, ?_, ?_⟩
  · rintro ⟨_, terminal, _⟩
    exact silent.2.2 (inputs.exhaustiveExclusivePositive h g terminal.identity terminal.ownership)
  · intro rival
    exact silent.2.2 (inputs.rivalPositive h g rival.1)

theorem cgtvRM (v : SICIIntegrated.Vocabulary Candidate Experience)
    (t : ConsciousTerminalVocabulary Logic Candidate) (g : SICIIntegrated.Ledger Candidate)
    (source : Prop) (occurs : ∃ e, v.experience e) (complete : SICIIntegrated.Complete v g)
    (book : SICIIntegrated.BookInputs v g source)
    (inputs : TerminalInputs t qualificationDifference) :
    SICIIntegrated.ConsciousGround v g ∧ TrueVoidCoreCG v t g := by
  obtain ⟨consciousGround, sici⟩ := SICIIntegrated.siciEndToEnd v g source occurs complete book
  have noAlien : NoIndependentAlienGroundCG v g :=
    DreamAudit.noIndependentAlien v.actualRoot (v.onticInternal g) (v.independentAlien g)
      (fun r actual => (sici r actual).1) (fun r actual => (sici r actual).2)
  have profile : RootTerminalProfileCG v t g :=
    ⟨noAlien, noDeterminateOwner inputs g, noNamedFloor inputs g, rootWithdrawal inputs g⟩
  exact ⟨consciousGround, (rootModeRoleEquiv v t g).mp profile⟩

end ConsciousGround

/-!
The scope test concerns the identity of a form in its submitted terminal
role. A criterion is constitutive when the role requires that criterion.
The removal test holds every other criterion available. The ground or
experience being described can still be present after that test.
-/
namespace ConstitutiveScope

variable {Criterion : Type}

def RetainsRole (required available : Criterion → Prop) : Prop :=
  ∀ c, required c → available c

def WithoutCriterion (removed : Criterion) : Criterion → Prop :=
  fun c => c ≠ removed

def BoundaryAt (required : Criterion → Prop) (removed : Criterion) : Prop :=
  RetainsRole required (fun _ => True) ∧
  ¬ RetainsRole required (WithoutCriterion removed)

def FrameBound (required : Criterion → Prop) : Prop :=
  ∃ removed, BoundaryAt required removed

def FrameworkIndependent (required : Criterion → Prop) : Prop :=
  ∀ removed, RetainsRole required (WithoutCriterion removed)

theorem boundaryAtRequired {required : Criterion → Prop} {c : Criterion} (hc : required c) :
    BoundaryAt required c := by
  refine ⟨fun _ _ => True.intro, ?_⟩
  intro retained
  exact retained c hc rfl

theorem frameBoundExcludesIndependence {required : Criterion → Prop} (bound : FrameBound required) :
    ¬ FrameworkIndependent required := by
  rintro independent
  obtain ⟨c, _, losesRole⟩ := bound
  exact losesRole (independent c)

-- Identity criteria concern the candidate's submitted role. Qualification
-- criteria concern reality-directed certification within a particular logic.
structure Presentation (Logic Candidate Ground Criterion : Type) where
  actualSystem : Logic → Prop
  rtc : Logic → Candidate → Prop
  cert : Logic → Candidate → Prop
  exclusive : Logic → Candidate → Prop
  realityQualified : Logic → Candidate → Prop
  qualificationCriteria : Logic → Candidate → Criterion → Prop
  identityCriteria : Candidate → Criterion → Prop
  claimExhaustiveIdentity : Candidate → Ground → Prop
  claimExclusiveOwnership : Candidate → Ground → Prop
  proposeDistinctRival : Candidate → Ground → Prop
  submitRootPredicate : Candidate → Ground → Prop
  finalGroundAdequacy : Candidate → Prop
  exclusiveOwnerAdequacy : Candidate → Ground → Prop

def Presentation.terminal (p : Presentation Logic Candidate Ground Criterion) :
    TerminalVocabulary Logic Candidate Ground where
  actualSystem := p.actualSystem
  rtc := p.rtc
  cert := p.cert
  exclusive := p.exclusive
  realityQualified := p.realityQualified
  nontrivial l f := ∃ c, p.qualificationCriteria l f c
  boundary l f := FrameBound (p.qualificationCriteria l f)
  automaticImmunity l f := FrameworkIndependent (p.qualificationCriteria l f)
  claimsExhaustiveIdentity := p.claimExhaustiveIdentity
  claimsExclusiveOwnership f g := p.claimExclusiveOwnership f g ∧ ∃ c, p.identityCriteria f c
  admissibleRival f g := p.proposeDistinctRival f g ∧ ∃ c, p.identityCriteria f c
  rootTerminalPredicate f g := p.submitRootPredicate f g ∧ ∃ c, p.identityCriteria f c
  positiveTerminalCommitment f := ∃ c, p.identityCriteria f c
  determinateUse f := ∃ c, p.identityCriteria f c
  distinguishableRole f := FrameBound (p.identityCriteria f)
  objectifiable f := FrameBound (p.identityCriteria f)
  nonObjectifiable f := ∀ c, ¬ p.identityCriteria f c
  eligibleFinalGround f := p.finalGroundAdequacy f ∧ FrameworkIndependent (p.identityCriteria f)
  eligibleExclusiveOwner f g :=
    p.exclusiveOwnerAdequacy f g ∧ FrameworkIndependent (p.identityCriteria f)

def Presentation.qualificationDifferenceAt (p : Presentation Logic Candidate Ground Criterion)
    (c : Criterion) (l : Logic) (f : Candidate) : Prop :=
  BoundaryAt (p.qualificationCriteria l f) c

theorem terminalInputs (p : Presentation Logic Candidate Ground Criterion) :
    TerminalInputs p.terminal p.qualificationDifferenceAt where
  qdl := by
    intro _ _ _ nontrivial
    obtain ⟨c, required⟩ := nontrivial
    exact ⟨c, boundaryAtRequired required⟩
  differenceMarksBoundary := fun _ _ c difference => ⟨c, difference⟩
  noBoundaryImmunity := fun _ _ _ boundary => frameBoundExcludesIndependence boundary
  exhaustiveExclusivePositive := fun _ _ _ exclusiveClaim => exclusiveClaim.2
  rivalPositive := fun _ _ rival => rival.2
  predicatePositive := fun _ _ predicate => predicate.2
  positiveRole := by
    intro _ positive
    obtain ⟨c, required⟩ := positive
    exact ⟨⟨c, required⟩, ⟨c, boundaryAtRequired required⟩⟩
  roleObjectifiable := fun _ _ distinguishable => distinguishable
  nrfNamed := fun _ _ _ bound eligible => frameBoundExcludesIndependence bound eligible.2
  nrfRival := fun _ _ _ bound eligible => frameBoundExcludesIndependence bound eligible.2
  nrfPredicate := fun _ _ _ bound eligible => frameBoundExcludesIndependence bound eligible.2

theorem cgtvWithConstitutiveScope {Experience : Type}
    (v : SICIIntegrated.Vocabulary Candidate Experience)
    (p : Presentation Logic Candidate (SICIIntegrated.Ledger Candidate) Criterion)
    (g : SICIIntegrated.Ledger Candidate) (source : Prop)
    (occurs : ∃ e, v.experience e) (complete : SICIIntegrated.Complete v g)
    (book : SICIIntegrated.BookInputs v g source) :
    SICIIntegrated.ConsciousGround v g ∧ TrueVoidCoreCG v p.terminal g :=
  cgtvRM v p.terminal g source occurs complete book (terminalInputs p)

end ConstitutiveScope

namespace FromExperience

open ExperienceCriteria

variable {E Q R Criterion : Type}

def NoIndependentAlienGround (v : Reality E Q R) (l : Ledger E Q R) : Prop :=
  ¬ ∃ r, v.actualRoot r ∧
    (¬ Direct.OnticInternalByResponsibility v l r ∨ Direct.StrictAlienByResponsibility v l r)

def TrueVoidByResponsibility (v : Reality E Q R) (l : Ledger E Q R)
    (p : ConstitutiveScope.Presentation Logic Candidate (Ledger E Q R) Criterion) : Prop :=
  DreamAudit.TrueVoidRootMode (NoIndependentAlienGround v l)
    (¬ ∃ f, DeterminateTerminalOwner p.terminal f l)
    (¬ ∃ f, NamedResidualFloor p.terminal f l) (RootPredicateWithdrawal p.terminal l)

theorem cgtvForEveryCompleteLedger (v : Reality E Q R)
    (p : ConstitutiveScope.Presentation Logic Candidate (Ledger E Q R) Criterion)
    (occurs : ∃ e, v.occurs e) (l : Ledger E Q R) (full : CompleteForSameReality v l) :
    ThreeCriteria v l ∧ TrueVoidByResponsibility v l p := by
  have sici := Direct.fromExperienceDirect v occurs l full
  have noAlien : NoIndependentAlienGround v l :=
    DreamAudit.noIndependentAlien v.actualRoot
      (Direct.OnticInternalByResponsibility v l) (Direct.StrictAlienByResponsibility v l)
      (fun r actual => (sici r actual).1) (fun r actual => (sici r actual).2)
  have terminal := ConstitutiveScope.terminalInputs p
  exact ⟨criteriaDerived v l occurs full, DreamAudit.cgtvEstablished _ _ _ _ noAlien
    (noDeterminateOwner terminal l) (noNamedFloor terminal l) (rootWithdrawal terminal l)⟩

theorem cgtvFromExperience (v : Reality E Q R)
    (p : ConstitutiveScope.Presentation Logic Candidate (Ledger E Q R) Criterion)
    (occurs : ∃ e, v.occurs e) :
    ∃ l, CompleteForSameReality v l ∧ ThreeCriteria v l ∧ TrueVoidByResponsibility v l p := by
  obtain ⟨l, full⟩ := Completeness.satisfiableForAnyStipulatedReality v
  exact ⟨l, full, cgtvForEveryCompleteLedger v p occurs l full⟩

end FromExperience
end ConsciousnessTrueVoid

#print axioms ConsciousnessTrueVoid.sameLogicRtob
#print axioms ConsciousnessTrueVoid.silentHNeutrality
#print axioms ConsciousnessTrueVoid.rootModeRoleEquiv
#print axioms ConsciousnessTrueVoid.cgtvRM
#print axioms ConsciousnessTrueVoid.ConstitutiveScope.frameBoundExcludesIndependence
#print axioms ConsciousnessTrueVoid.ConstitutiveScope.terminalInputs
#print axioms ConsciousnessTrueVoid.FromExperience.cgtvFromExperience

/-!
## Affective orientation and rational stabilization

This section formalizes the constitutive claims in the appendix
VPIR / AIRD / AGRT and LNRGN / LCRS. A goal's priority has a finite
certificate of contributions from active ideals. A finite lived story
has actual transitions with memory, stable roles, and elapsed time.
-/

namespace DreamAudit.AffectAndReason

universe u v w x

section PracticalReason

variable {World : Type u} {Ideal : Type v} {Goal : Type w} {Rule : Type x}

structure Practice (World : Type u) (Ideal : Type v) (Goal : Type w) (Rule : Type x) where
  activeIdeal : World → Ideal → Prop
  value : Ideal → Goal → Nat
  means : Rule → Goal → Prop
  persists : World → Goal → Option Rule → Prop

def goalWeight (value : Ideal → Goal → Nat) (goal : Goal) : List Ideal → Nat
  | [] => 0
  | ideal :: rest => value ideal goal + goalWeight value goal rest

theorem weightHasSource (value : Ideal → Goal → Nat) (goal : Goal)
    (ideals : List Ideal) (positive : 0 < goalWeight value goal ideals) :
    ∃ ideal, ideal ∈ ideals ∧ 0 < value ideal goal := by
  induction ideals with
  | nil => exact False.elim (Nat.not_lt_zero 0 positive)
  | cons first rest ih =>
    by_cases h : 0 < value first goal
    · exact ⟨first, List.mem_cons_self, h⟩
    · have zero : value first goal = 0 := Nat.eq_zero_of_not_pos h
      have restPositive : 0 < goalWeight value goal rest := by
        simpa [goalWeight, zero] using positive
      obtain ⟨source, active, weight⟩ := ih restPositive
      exact ⟨source, List.mem_cons_of_mem first active, weight⟩

def GoalPriority (p : Practice World Ideal Goal Rule) (world : World) (goal : Goal) : Prop :=
  ∃ sources : List Ideal, (∀ ideal, ideal ∈ sources → p.activeIdeal world ideal) ∧
    0 < goalWeight p.value goal sources

def PracticalRole (p : Practice World Ideal Goal Rule) (r : Rule) (world : World) (goal : Goal) : Prop :=
  p.means r goal ∧ GoalPriority p world goal

def PracticalRoleFromIdeal (p : Practice World Ideal Goal Rule)
    (r : Rule) (world : World) (goal : Goal) (ideal : Ideal) : Prop :=
  p.means r goal ∧ p.activeIdeal world ideal ∧ 0 < p.value ideal goal

def AffectPresent (p : Practice World Ideal Goal Rule) (world : World) : Prop :=
  ∃ ideal, p.activeIdeal world ideal

-- VPIR. Means and goal priority are supplied by different parts of the model.
theorem vpir (p : Practice World Ideal Goal Rule) (r : Rule) (world : World) (goal : Goal)
    (role : PracticalRole p r world goal) :
    ∃ ideal, PracticalRoleFromIdeal p r world goal ideal := by
  obtain ⟨sources, active, positive⟩ := role.2
  obtain ⟨ideal, member, contributes⟩ := weightHasSource p.value goal sources positive
  exact ⟨ideal, role.1, active ideal member, contributes⟩

theorem practicalRoleOfIdeal (p : Practice World Ideal Goal Rule)
    (r : Rule) (world : World) (goal : Goal) (ideal : Ideal)
    (source : PracticalRoleFromIdeal p r world goal ideal) : PracticalRole p r world goal := by
  refine ⟨source.1, [ideal], ?_, ?_⟩
  · intro a member
    rw [List.mem_singleton.mp member]
    exact source.2.1
  · simpa [goalWeight] using source.2.2

def Practice.withoutIdeal (p : Practice World Ideal Goal Rule)
    (removed : Ideal) : Practice World Ideal Goal Rule :=
  { p with activeIdeal := fun world ideal => p.activeIdeal world ideal ∧ ideal ≠ removed }

-- AIRD. Removing an ideal removes the role indexed by that very ideal.
theorem airdSameIdeal (p : Practice World Ideal Goal Rule)
    (r : Rule) (world : World) (goal : Goal) (removed : Ideal) :
    ¬ PracticalRoleFromIdeal (p.withoutIdeal removed) r world goal removed := by
  intro role
  exact role.2.1.2 rfl

-- Loss of the sole value source also removes the goal-level practical role.
theorem aird (p : Practice World Ideal Goal Rule)
    (r : Rule) (world : World) (goal : Goal) (removed : Ideal)
    (soleSource : ∀ ideal, p.activeIdeal world ideal → 0 < p.value ideal goal → ideal = removed) :
    ¬ PracticalRole (p.withoutIdeal removed) r world goal := by
  intro role
  obtain ⟨ideal, _, active, positive⟩ := vpir (p.withoutIdeal removed) r world goal role
  exact active.2 (soleSource ideal active.1 positive)

def GuardianRole (p : Practice World Ideal Goal Rule) (r : Rule) (world : World) : Prop :=
  ∃ goal, PracticalRole p r world goal ∧ p.persists world goal (some r) ∧ ¬ p.persists world goal none

-- AGRT. The deletion comparison fixes the world and goal.
theorem agrt (p : Practice World Ideal Goal Rule) (r : Rule) (world : World) (goal : Goal)
    (role : PracticalRole p r world goal) (withRule : p.persists world goal (some r))
    (withoutRule : ¬ p.persists world goal none) : GuardianRole p r world :=
  ⟨goal, role, withRule, withoutRule⟩

theorem guardianRoleSource (p : Practice World Ideal Goal Rule) :
    ∀ r world, GuardianRole p r world → AffectPresent p world := by
  intro r world guardian
  obtain ⟨goal, role, _, _⟩ := guardian
  obtain ⟨ideal, _, active, _⟩ := vpir p r world goal role
  exact ⟨ideal, active⟩

theorem noAffectNoGuardianDerived (p : Practice World Ideal Goal Rule) :
    ∀ world, ¬ AffectPresent p world → ∀ r, ¬ GuardianRole p r world :=
  DreamAudit.noAffectNoGuardian (AffectPresent p) (GuardianRole p) (guardianRoleSource p)

end PracticalReason

section PersistentNarrative

variable {Event : Type u} {Person : Type v} {Direction : Type w}

structure Episodes (Event : Type u) (Person : Type v) (Direction : Type w) where
  actual : Event → Prop
  moment : Event → Nat
  subject : Event → Person
  other : Event → Person
  direction : Event → Direction
  livedImportance : Event → Prop
  remembers : Event → Event → Prop

def SameDirectedRelation (s : Episodes Event Person Direction) (first latest : Event) : Prop :=
  s.subject first = s.subject latest ∧ s.other first = s.other latest ∧
    s.direction first = s.direction latest

structure EpisodeLink (s : Episodes Event Person Direction) (first latest : Event) : Prop where
  origin : s.actual first
  arrival : s.actual latest
  advances : s.moment first < s.moment latest
  remembers : s.remembers latest first
  retains : SameDirectedRelation s first latest

-- A finite, nonempty history through actual continuation events.
inductive History (Link : Event → Event → Prop) : Event → Event → Prop where
  | one {first latest} : Link first latest → History Link first latest
  | extend {first middle latest} :
      History Link first middle → Link middle latest → History Link first latest

theorem History.map {Link Next : Event → Event → Prop} {first latest : Event}
    (history : History Link first latest) (includeLink : ∀ a b, Link a b → Next a b) :
    History Next first latest := by
  induction history with
  | one link => exact .one (includeLink _ _ link)
  | extend _ link ih => exact .extend ih (includeLink _ _ link)

theorem History.lastLink {Link : Event → Event → Prop} {first latest : Event}
    (history : History Link first latest) : ∃ prior, Link prior latest := by
  cases history with
  | one link => exact ⟨_, link⟩
  | extend _ link => exact ⟨_, link⟩

def PersistentLoveNarrative (s : Episodes Event Person Direction) (first latest : Event) : Prop :=
  s.livedImportance first ∧ s.subject first ≠ s.other first ∧ History (EpisodeLink s) first latest

structure Continuity (s : Episodes Event Person Direction) (first latest : Event) : Prop where
  origin : s.actual first
  arrival : s.actual latest
  advances : s.moment first < s.moment latest
  retains : SameDirectedRelation s first latest

theorem continuityAlongHistory (s : Episodes Event Person Direction) {first latest : Event}
    (history : History (EpisodeLink s) first latest) : Continuity s first latest := by
  induction history with
  | one link => exact ⟨link.origin, link.arrival, link.advances, link.retains⟩
  | extend _ link ih =>
    obtain ⟨a, b, d⟩ := ih.retains
    obtain ⟨c, e, f⟩ := link.retains
    exact ⟨ih.origin, link.arrival, Nat.lt_trans ih.advances link.advances,
      a.trans c, b.trans e, d.trans f⟩

-- LNRGN. Continuity and a memory link are necessary for this same lived history.
theorem lnrgn (s : Episodes Event Person Direction) (first latest : Event)
    (story : PersistentLoveNarrative s first latest) :
    Continuity s first latest ∧ ∃ prior, s.remembers latest prior := by
  obtain ⟨prior, link⟩ := story.2.2.lastLink
  exact ⟨continuityAlongHistory s story.2.2, ⟨prior, link.remembers⟩⟩

structure RationalStabilization (s : Episodes Event Person Direction)
    (links : List (Event × Event)) (first latest : Event) : Prop where
  follows : History (fun a b => (a, b) ∈ links) first latest
  stableActualLinks : ∀ pair, pair ∈ links → EpisodeLink s pair.1 pair.2

theorem recordActualStabilization (s : Episodes Event Person Direction) {first latest : Event}
    (history : History (EpisodeLink s) first latest) :
    ∃ links, RationalStabilization s links first latest := by
  induction history with
  | @one b link =>
    refine ⟨[(first, b)], ⟨History.one List.mem_cons_self, ?_⟩⟩
    intro pair member
    cases member with
    | head => exact link
    | tail _ absent => cases absent
  | @extend b c _ link ih =>
    obtain ⟨links, recorded⟩ := ih
    have lifted : History (fun x y => (x, y) ∈ (b, c) :: links) first b :=
      recorded.follows.map (fun _ _ member => List.mem_cons_of_mem (b, c) member)
    refine ⟨(b, c) :: links, ⟨History.extend lifted List.mem_cons_self, ?_⟩⟩
    intro pair member
    cases member with
    | head => exact link
    | tail _ earlier => exact recorded.stableActualLinks pair earlier

-- LCRS. Reconstruct a stable transition structure from the actual history.
theorem lcrs (s : Episodes Event Person Direction) (first latest : Event)
    (story : PersistentLoveNarrative s first latest) :
    ∃ links, RationalStabilization s links first latest :=
  recordActualStabilization s story.2.2

theorem lnrgnMemoryWithdrawal (s : Episodes Event Person Direction) (first latest : Event) :
    ¬ PersistentLoveNarrative { s with remembers := fun _ _ => False } first latest := by
  intro story
  obtain ⟨_, absent⟩ := (lnrgn { s with remembers := fun _ _ => False } first latest story).2
  exact absent

end PersistentNarrative
end DreamAudit.AffectAndReason

#print axioms DreamAudit.AffectAndReason.vpir
#print axioms DreamAudit.AffectAndReason.airdSameIdeal
#print axioms DreamAudit.AffectAndReason.aird
#print axioms DreamAudit.AffectAndReason.agrt
#print axioms DreamAudit.AffectAndReason.guardianRoleSource
#print axioms DreamAudit.AffectAndReason.noAffectNoGuardianDerived
#print axioms DreamAudit.AffectAndReason.lnrgn
#print axioms DreamAudit.AffectAndReason.lcrs
#print axioms DreamAudit.AffectAndReason.lnrgnMemoryWithdrawal

/-!
## Miracle and divine power

R6 and formal cores XX–XXI of the appendix. The root proof uses a witnessed
occurrence and the True Void proof for the same complete ledger. The
episode indexes the witness to occurrence. The rule argument measures
constitutive priority. The five dynamic roles are established using actual
transitions and their scope-specific effects.
-/

namespace DreamAudit.MiracleAndDivinePower

open ExperienceCriteria ConsciousnessTrueVoid

section Miracle

variable {E Q R Logic Candidate Criterion : Type}

structure MiracleCore (v : Reality E Q R)
    (p : ConstitutiveScope.Presentation Logic Candidate (Ledger E Q R) Criterion)
    (l : Ledger E Q R) (e : E) : Prop where
  occurs : v.occurs e
  complete : CompleteForSameReality v l
  trueVoid : FromExperience.TrueVoidByResponsibility v l p

theorem miracleOnCompleteLedger (v : Reality E Q R)
    (p : ConstitutiveScope.Presentation Logic Candidate (Ledger E Q R) Criterion)
    (l : Ledger E Q R) (e : E) (actual : v.occurs e) (complete : CompleteForSameReality v l) :
    MiracleCore v p l e :=
  ⟨actual, complete, (FromExperience.cgtvForEveryCompleteLedger v p ⟨e, actual⟩ l complete).2⟩

theorem miracleFromOccurrence (v : Reality E Q R)
    (p : ConstitutiveScope.Presentation Logic Candidate (Ledger E Q R) Criterion)
    (e : E) (actual : v.occurs e) : ∃ l, MiracleCore v p l e := by
  obtain ⟨l, complete, _, trueVoid⟩ := FromExperience.cgtvFromExperience v p ⟨e, actual⟩
  exact ⟨l, actual, complete, trueVoid⟩

-- The manifestation face retains this occurrence in the same complete ledger.
theorem MiracleCore.manifestationFace {v : Reality E Q R}
    {p : ConstitutiveScope.Presentation Logic Candidate (Ledger E Q R) Criterion}
    {l : Ledger E Q R} {e : E} (core : MiracleCore v p l e) :
    v.occurs e ∧ RetainsSpecificity v l e :=
  ⟨core.occurs, core.complete.1 e core.occurs⟩

-- Any submitted name for void is subject to the same test for a final floor.
theorem MiracleCore.voidOfVoid {v : Reality E Q R}
    {p : ConstitutiveScope.Presentation Logic Candidate (Ledger E Q R) Criterion}
    {l : Ledger E Q R} {e : E} (core : MiracleCore v p l e) (voidName : Candidate) :
    ¬ NamedResidualFloor p.terminal voidName l :=
  fun floor => core.trueVoid.1.2.2 ⟨voidName, floor⟩

-- A terminal owner here entails exhaustive identity and exclusive ownership.
theorem MiracleCore.noExhaustiveTerminalOwner {v : Reality E Q R}
    {p : ConstitutiveScope.Presentation Logic Candidate (Ledger E Q R) Criterion}
    {l : Ledger E Q R} {e : E} (core : MiracleCore v p l e) :
    ¬ ∃ form, DeterminateTerminalOwner p.terminal form l :=
  core.trueVoid.1.2.1

def MiracleProjection (v : Reality E Q R)
    (p : ConstitutiveScope.Presentation Logic Candidate (Ledger E Q R) Criterion)
    (l : Ledger E Q R) (represents : E → Candidate → Prop) (e : E) : Prop :=
  v.occurs e ∧ ¬ ∃ form, represents e form ∧ DeterminateTerminalOwner p.terminal form l

theorem MiracleCore.projection {v : Reality E Q R}
    {p : ConstitutiveScope.Presentation Logic Candidate (Ledger E Q R) Criterion}
    {l : Ledger E Q R} {e : E} (core : MiracleCore v p l e) (represents : E → Candidate → Prop) :
    MiracleProjection v p l represents e := by
  refine ⟨core.occurs, ?_⟩
  rintro ⟨form, _, owner⟩
  exact core.noExhaustiveTerminalOwner ⟨form, owner⟩

-- A registered observation supplies a contrast with a reference case.
-- The binary cut factors through the readout of that observation.
theorem actualFirstTrace (v : Reality E Q R) {Reading : Type} (readout : E → Reading)
    (e reference : E) (actual : v.occurs e) (different : readout reference ≠ readout e) :
    ∃ cut : E → Bool, v.occurs e ∧ cut e = false ∧ cut reference = true ∧
      (∀ bit, ∃ caseOf, cut caseOf = bit) := by
  classical
  let cut : E → Bool := fun caseOf => if readout caseOf = readout e then false else true
  have origin : cut e = false := by simp [cut]
  have contrast : cut reference = true := by simp [cut, different]
  refine ⟨cut, actual, origin, contrast, ?_⟩
  intro bit
  cases bit with
  | false => exact ⟨e, origin⟩
  | true => exact ⟨reference, contrast⟩

theorem binaryCutRequiresTwoCases {cut : E → Bool} (onto : ∀ bit, ∃ caseOf, cut caseOf = bit) :
    ∃ a b : E, a ≠ b := by
  obtain ⟨a, ha⟩ := onto false
  obtain ⟨b, hb⟩ := onto true
  refine ⟨a, b, ?_⟩
  intro same
  have impossible : false = true := ha.symm.trans ((congrArg cut same).trans hb)
  cases impossible

theorem miracleWithFirstTrace (v : Reality E Q R)
    (p : ConstitutiveScope.Presentation Logic Candidate (Ledger E Q R) Criterion)
    {Reading : Type} (readout : E → Reading) (e reference : E)
    (actual : v.occurs e) (different : readout reference ≠ readout e) :
    ∃ (l : Ledger E Q R) (cut : E → Bool), MiracleCore v p l e ∧ cut e = false ∧
      cut reference = true ∧ (∀ bit, ∃ caseOf, cut caseOf = bit) := by
  obtain ⟨l, miracle⟩ := miracleFromOccurrence v p e actual
  obtain ⟨cut, _, origin, contrast, onto⟩ := actualFirstTrace v readout e reference actual different
  exact ⟨l, cut, miracle, origin, contrast, onto⟩

end Miracle

section RuleOrigin

variable {Difference Rule : Type}

-- The operational distinction condition states what a working rule uses.
structure RuleSystem (Difference Rule : Type) where
  actual : Difference → Prop
  operational : Rule → Prop
  uses : Rule → Difference → Prop
  supplies : Rule → Difference → Prop
  distinctionCondition : ∀ r, operational r → ∃ input, actual input ∧ uses r input

-- Distinct evaluated outcomes certify a difference between admitted inputs.
def RuleSystem.ofRegisteredOperations {State Outcome : Type}
    (admitted : State → Prop) (inputs : Rule → State × State) (evaluate : Rule → State → Outcome)
    (supplies : Rule → (State × State) → Prop) : RuleSystem (State × State) Rule where
  actual input := admitted input.1 ∧ admitted input.2 ∧ input.1 ≠ input.2
  operational r := admitted (inputs r).1 ∧ admitted (inputs r).2 ∧
    evaluate r (inputs r).1 ≠ evaluate r (inputs r).2
  uses r input := input = inputs r
  supplies := supplies
  distinctionCondition := by
    rintro r ⟨admittedA, admittedB, difference⟩
    refine ⟨inputs r, ⟨admittedA, admittedB, ?_⟩, rfl⟩
    exact fun same => difference (congrArg (evaluate r) same)

def FirstDifference (s : RuleSystem Difference Rule) (prior : Difference → Difference → Prop)
    (cut : Difference) : Prop :=
  s.actual cut ∧ ¬ ∃ earlier, s.actual earlier ∧ prior earlier cut

def NoncircularRuleOrigin (s : RuleSystem Difference Rule) (prior : Difference → Difference → Prop)
    (r : Rule) (cut : Difference) : Prop :=
  s.operational r ∧ s.supplies r cut ∧ ∀ input, s.uses r input → prior input cut

theorem noRuleOriginForFirstDifference (s : RuleSystem Difference Rule)
    {prior : Difference → Difference → Prop} {cut : Difference} (first : FirstDifference s prior cut)
    (r : Rule) : ¬ NoncircularRuleOrigin s prior r cut := by
  intro origin
  obtain ⟨input, actual, used⟩ := s.distinctionCondition r origin.1
  exact first.2 ⟨input, actual, origin.2.2 input used⟩

theorem noRuleOriginForOwnPrerequisite (s : RuleSystem Difference Rule)
    {prior : Difference → Difference → Prop} (wellFounded : WellFounded prior)
    {r : Rule} {cut : Difference} (used : s.uses r cut) : ¬ NoncircularRuleOrigin s prior r cut := by
  have noSelf : ∀ d, ¬ prior d d :=
    fun d => wellFounded.induction (C := fun x => ¬ prior x x) d fun x ih step => ih x step step
  exact fun origin => noSelf cut (origin.2.2 cut used)

-- A well-founded constitutive scope with an actual distinction has a first cut.
theorem firstActualDifference (s : RuleSystem Difference Rule) {prior : Difference → Difference → Prop}
    (wellFounded : WellFounded prior) (nonempty : ∃ cut, s.actual cut) :
    ∃ cut, FirstDifference s prior cut := by
  classical
  obtain ⟨witness, actual⟩ := nonempty
  refine wellFounded.induction witness (C := fun d => s.actual d → ∃ cut, FirstDifference s prior cut)
    ?_ actual
  intro current smaller currentActual
  by_cases hasEarlier : ∃ earlier, s.actual earlier ∧ prior earlier current
  · obtain ⟨earlier, earlierActual, earlierPrior⟩ := hasEarlier
    exact smaller earlier earlierPrior earlierActual
  · exact ⟨current, currentActual, hasEarlier⟩

theorem actualFirstDifferenceWithoutRuleOrigin (s : RuleSystem Difference Rule)
    {prior : Difference → Difference → Prop} (wellFounded : WellFounded prior)
    (nonempty : ∃ cut, s.actual cut) :
    ∃ cut, FirstDifference s prior cut ∧ ∀ r, ¬ NoncircularRuleOrigin s prior r cut := by
  obtain ⟨cut, first⟩ := firstActualDifference s wellFounded nonempty
  exact ⟨cut, first, noRuleOriginForFirstDifference s first⟩

end RuleOrigin

section DynamicManifestation

variable {E Q R Form Mode : Type}

structure Dynamics (E Form Mode : Type) where
  step : E → E → Prop
  canReach : E → Mode → Prop
  realized : E → Mode → Prop
  claimsClosure : E → Form → Prop
  excludes : Form → Mode → Prop

def Reachable (d : Dynamics E Form Mode) (e : E) (mode : Mode) : Prop :=
  d.canReach e mode ∨ d.realized e mode

def LocalClosure (d : Dynamics E Form Mode) (e : E) (form : Form) : Prop :=
  d.claimsClosure e form ∧ ∀ mode, d.excludes form mode → ¬ Reachable d e mode

structure ActualStep (v : Reality E Q R) (d : Dynamics E Form Mode) (first latest : E) : Prop where
  initial : v.occurs first
  arrival : v.occurs latest
  advances : d.step first latest

def Differentiation (v : Reality E Q R) (d : Dynamics E Form Mode) (first latest : E) : Prop :=
  ActualStep v d first latest ∧
    (v.feltAs first ≠ v.feltAs latest ∨ ∃ mode, ¬ (Reachable d first mode ↔ Reachable d latest mode))

def Transformation (v : Reality E Q R) (d : Dynamics E Form Mode) (first latest : E) : Prop :=
  ActualStep v d first latest ∧ ∃ mode, ¬ (Reachable d first mode ↔ Reachable d latest mode)

def Withdrawal (v : Reality E Q R) (d : Dynamics E Form Mode) (first latest : E) : Prop :=
  ActualStep v d first latest ∧ ∃ form, LocalClosure d first form ∧ ¬ LocalClosure d latest form

def Reopening (v : Reality E Q R) (d : Dynamics E Form Mode) (first latest : E) : Prop :=
  ActualStep v d first latest ∧ ∃ mode, ¬ Reachable d first mode ∧ d.realized latest mode

theorem differentiationOfQualitativeChange {v : Reality E Q R} {d : Dynamics E Form Mode}
    {first latest : E} (step : ActualStep v d first latest)
    (different : v.feltAs first ≠ v.feltAs latest) : Differentiation v d first latest :=
  ⟨step, Or.inl different⟩

theorem differentiationOfTransformation {v : Reality E Q R} {d : Dynamics E Form Mode}
    {first latest : E} (change : Transformation v d first latest) : Differentiation v d first latest :=
  ⟨change.1, Or.inr change.2⟩

-- UCSRT applied to an actual scope change with a structural-shadow witness.
theorem realShadowOfTransformation {v : Reality E Q R} {d : Dynamics E Form Mode}
    (shadow : E → E → Prop) {first latest : E} (structural : shadow latest first)
    (change : Transformation v d first latest) :
    ∃ s, shadow s first ∧ Differentiation v d first s :=
  DreamAudit.realShadow v.occurs
    (fun e => ∃ s, Transformation v d e s) shadow
    (fun s e => Transformation v d e s)
    (fun s e => shadow s e ∧ Transformation v d e s)
    (fun s e => shadow s e ∧ Differentiation v d e s)
    first change.1.initial ⟨latest, change⟩ ⟨latest, structural, change⟩
    (fun _ _ _ structuralChange actualChange => ⟨structuralChange, actualChange⟩)
    (fun _ witness => ⟨witness.1, differentiationOfTransformation witness.2⟩)

theorem transformationOfReopening {v : Reality E Q R} {d : Dynamics E Form Mode}
    {first latest : E} (opening : Reopening v d first latest) : Transformation v d first latest := by
  obtain ⟨step, mode, unavailable, realized⟩ := opening
  exact ⟨step, mode, fun same => unavailable (same.mpr (Or.inr realized))⟩

-- The closure test holds its form and exclusion condition fixed across the step.
theorem withdrawalOfNewReachability {v : Reality E Q R} {d : Dynamics E Form Mode}
    {first latest : E} (step : ActualStep v d first latest) {form : Form} {mode : Mode}
    (closed : LocalClosure d first form) (excluded : d.excludes form mode)
    (reachable : Reachable d latest mode) : Withdrawal v d first latest :=
  ⟨step, form, closed, fun stillClosed => stillClosed.2 mode excluded reachable⟩

structure ActualDisplacement (v : Reality E Q R) (d : Dynamics E Form Mode)
    (first latest : E) (form : Form) (mode : Mode) : Prop where
  step : ActualStep v d first latest
  closure : LocalClosure d first form
  excluded : d.excludes form mode
  newCarrier : d.realized latest mode

theorem ActualDisplacement.reopening {v : Reality E Q R} {d : Dynamics E Form Mode}
    {first latest : E} {form : Form} {mode : Mode}
    (displacement : ActualDisplacement v d first latest form mode) : Reopening v d first latest :=
  ⟨displacement.step, mode, displacement.closure.2 mode displacement.excluded, displacement.newCarrier⟩

theorem ActualDisplacement.withdrawal {v : Reality E Q R} {d : Dynamics E Form Mode}
    {first latest : E} {form : Form} {mode : Mode}
    (displacement : ActualDisplacement v d first latest form mode) : Withdrawal v d first latest :=
  withdrawalOfNewReachability displacement.step displacement.closure displacement.excluded
    (Or.inr displacement.newCarrier)

-- The same actual occurrence anchors M, D, T, W and R.
-- The individual roles may have different witnessed continuations.
structure DivinePower (v : Reality E Q R) (d : Dynamics E Form Mode) (e : E) : Prop where
  manifestation : v.occurs e
  differentiation : ∃ latest, Differentiation v d e latest
  transformation : ∃ latest, Transformation v d e latest
  withdrawal : ∃ latest, Withdrawal v d e latest
  reopening : ∃ latest, Reopening v d e latest

theorem divinePowerOfActualDisplacement {v : Reality E Q R} {d : Dynamics E Form Mode}
    {first latest : E} {form : Form} {mode : Mode}
    (displacement : ActualDisplacement v d first latest form mode) : DivinePower v d first := by
  have reopened := displacement.reopening
  have transformed := transformationOfReopening reopened
  exact ⟨displacement.step.initial, ⟨latest, differentiationOfTransformation transformed⟩,
    ⟨latest, transformed⟩, ⟨latest, displacement.withdrawal⟩, ⟨latest, reopened⟩⟩

-- One occurrence can be witnessed in both its factual and its dynamic aspect.
structure SameOccurrence {Logic Candidate Criterion : Type}
    (v : Reality E Q R) (p : ConstitutiveScope.Presentation Logic Candidate (Ledger E Q R) Criterion)
    (d : Dynamics E Form Mode) (l : Ledger E Q R) (e : E) : Prop where
  miracle : MiracleCore v p l e
  divinePower : DivinePower v d e

theorem sameOccurrenceOfActualDisplacement {Logic Candidate Criterion : Type}
    {v : Reality E Q R} (p : ConstitutiveScope.Presentation Logic Candidate (Ledger E Q R) Criterion)
    {d : Dynamics E Form Mode} {first latest : E} {form : Form} {mode : Mode}
    (displacement : ActualDisplacement v d first latest form mode) :
    ∃ l, SameOccurrence v p d l first := by
  obtain ⟨l, miracle⟩ := miracleFromOccurrence v p first displacement.step.initial
  exact ⟨l, miracle, divinePowerOfActualDisplacement displacement⟩

-- The root reading of unceasing occurrence admits real local closure.
theorem localClosureWithNoExhaustiveTermination {Logic Candidate Criterion : Type}
    {v : Reality E Q R} {p : ConstitutiveScope.Presentation Logic Candidate (Ledger E Q R) Criterion}
    {d : Dynamics E Form Mode} {l : Ledger E Q R} {e : E} {form : Form}
    (core : MiracleCore v p l e) (closed : LocalClosure d e form) :
    LocalClosure d e form ∧ (¬ ∃ owner, DeterminateTerminalOwner p.terminal owner l) :=
  ⟨closed, core.noExhaustiveTerminalOwner⟩

-- An explicit model separates actual occurrence from a realized reopening.
theorem occurrenceCanLackReopening :
    ∃ (v : Reality Unit Unit Unit) (d : Dynamics Unit Unit Unit),
      v.occurs () ∧ ¬ ∃ latest, Reopening v d () latest := by
  let reality : Reality Unit Unit Unit :=
    ⟨fun _ => True, fun _ => (), fun _ => True, fun _ _ => False⟩
  let dynamics : Dynamics Unit Unit Unit :=
    ⟨fun _ _ => True, fun _ _ => False, fun _ _ => False, fun _ _ => True, fun _ _ => True⟩
  refine ⟨reality, dynamics, True.intro, ?_⟩
  rintro ⟨_, _, _, _, realized⟩
  exact realized

theorem miracleWithoutWitnessedReopening {Logic Candidate Criterion : Type}
    (p : ConstitutiveScope.Presentation Logic Candidate (Ledger Unit Unit Unit) Criterion) :
    ∃ (v : Reality Unit Unit Unit) (d : Dynamics Unit Unit Unit) (l : Ledger Unit Unit Unit),
      MiracleCore v p l () ∧ ¬ DivinePower v d () := by
  obtain ⟨v, d, actual, noReopening⟩ := occurrenceCanLackReopening
  obtain ⟨l, miracle⟩ := miracleFromOccurrence v p () actual
  exact ⟨v, d, l, miracle, fun power => noReopening power.reopening⟩

end DynamicManifestation
end DreamAudit.MiracleAndDivinePower

#print axioms DreamAudit.MiracleAndDivinePower.miracleFromOccurrence
#print axioms DreamAudit.MiracleAndDivinePower.MiracleCore.manifestationFace
#print axioms DreamAudit.MiracleAndDivinePower.MiracleCore.voidOfVoid
#print axioms DreamAudit.MiracleAndDivinePower.MiracleCore.projection
#print axioms DreamAudit.MiracleAndDivinePower.actualFirstTrace
#print axioms DreamAudit.MiracleAndDivinePower.binaryCutRequiresTwoCases
#print axioms DreamAudit.MiracleAndDivinePower.miracleWithFirstTrace
#print axioms DreamAudit.MiracleAndDivinePower.RuleSystem.ofRegisteredOperations
#print axioms DreamAudit.MiracleAndDivinePower.noRuleOriginForOwnPrerequisite
#print axioms DreamAudit.MiracleAndDivinePower.actualFirstDifferenceWithoutRuleOrigin
#print axioms DreamAudit.MiracleAndDivinePower.realShadowOfTransformation
#print axioms DreamAudit.MiracleAndDivinePower.ActualDisplacement.reopening
#print axioms DreamAudit.MiracleAndDivinePower.ActualDisplacement.withdrawal
#print axioms DreamAudit.MiracleAndDivinePower.divinePowerOfActualDisplacement
#print axioms DreamAudit.MiracleAndDivinePower.sameOccurrenceOfActualDisplacement
#print axioms DreamAudit.MiracleAndDivinePower.localClosureWithNoExhaustiveTermination
#print axioms DreamAudit.MiracleAndDivinePower.occurrenceCanLackReopening
#print axioms DreamAudit.MiracleAndDivinePower.miracleWithoutWitnessedReopening

/-!
## Testing SICI across interpretations

The two accounts use aligned referents for episodes, qualities and roots. They can use different
basic relations for constitution. For instance, one direct basis may correspond to several steps
in the other account. The interpretation of each account's vocabulary must be supplied.
Removing an entry changes what the ledger includes while keeping reality's constitutive relation fixed.
-/

namespace SICIInterpretation

open ExperienceCriteria ExperienceCriteria.Direct

variable {E Q R : Type} {v w : Reality E Q R} {l : Ledger E Q R}

/-! ## Testing a translation through each side's immediate bases -/

/-- Every constitutive step in the first account reaches its endpoint in finitely many steps in the second. -/
def SimulatesSteps (v w : Reality E Q R) : Prop :=
  ∀ r h, v.responsibility h r → IntrinsicPath w r h

private theorem joinPaths {r a h : R}
    (head : IntrinsicPath v r a) (tail : IntrinsicPath v a h) : IntrinsicPath v r h := by
  induction tail with
  | seed => exact head
  | step _ edge ih => exact .step ih edge

private theorem mapPath (sim : SimulatesSteps v w) {r h : R}
    (path : IntrinsicPath v r h) : IntrinsicPath w r h := by
  induction path with
  | seed => exact .seed
  | step _ edge ih => exact joinPaths ih (sim _ _ edge)

theorem mutualSimulationIffSameBases :
    (SimulatesSteps v w ∧ SimulatesSteps w v) ↔
      ∀ r h, IntrinsicPath v r h ↔ IntrinsicPath w r h := by
  constructor
  · intro both r h
    exact ⟨mapPath both.1, mapPath both.2⟩
  · intro agree
    exact ⟨fun r h edge => (agree r h).mp (.step .seed edge),
           fun r h edge => (agree r h).mpr (.step .seed edge)⟩

/-- The accounts share occurrences, qualities and actual roots. The second supplies its own immediate bases. -/
def withBasis (v : Reality E Q R) (basis : R → R → Prop) : Reality E Q R :=
  { v with responsibility := basis }

private theorem includedAlongPath (full : CompleteForSameReality v l) {r h : R}
    (included : l.includes r) (path : IntrinsicPath v r h) : l.includes h := by
  induction path with
  | seed => exact included
  | step _ edge ih => exact full.2.2 _ _ ih edge

/-- Mutual translation of steps implies agreement on all three judgments, including on incomplete ledgers. -/
theorem readingAgrees (v : Reality E Q R) (basis : R → R → Prop) (l : Ledger E Q R)
    (forward : SimulatesSteps v (withBasis v basis))
    (backward : SimulatesSteps (withBasis v basis) v) :
    (CompleteForSameReality v l ↔ CompleteForSameReality (withBasis v basis) l) ∧
    ∀ r, (OnticInternalByResponsibility v l r ↔
            OnticInternalByResponsibility (withBasis v basis) l r) ∧
         (StrictAlienByResponsibility v l r ↔
            StrictAlienByResponsibility (withBasis v basis) l r) := by
  have paths := mutualSimulationIffSameBases.mp ⟨forward, backward⟩
  constructor
  · constructor
    · intro full
      exact ⟨full.1, full.2.1, fun r h hr edge => includedAlongPath full hr (backward r h edge)⟩
    · intro full
      exact ⟨full.1, full.2.1, fun r h hr edge => includedAlongPath full hr (forward r h edge)⟩
  · intro r
    constructor
    · constructor
      · intro internal
        exact ⟨internal.1, fun h path => internal.2 h ((paths r h).mpr path)⟩
      · intro internal
        exact ⟨internal.1, fun h path => internal.2 h ((paths r h).mp path)⟩
    · constructor
      · rintro ⟨h, path, outside⟩
        exact ⟨h, (paths r h).mp path, outside⟩
      · rintro ⟨h, path, outside⟩
        exact ⟨h, (paths r h).mpr path, outside⟩

/-! ## Testing agreement about bases by removing individual entries -/

def omitFromLedger (l : Ledger E Q R) (b : R) : Ledger E Q R :=
  { l with includes := fun h => l.includes h ∧ h ≠ b }

/--
Removing only b from a complete ledger yields an outside witness for r exactly when b is
reachable from r, including r itself. The test concerns entries in an account. It makes no
assumption about physically intervening on the basis.
-/
theorem omissionTest (full : CompleteForSameReality v l) {r : R} (actual : v.actualRoot r)
    (b : R) :
    StrictAlienByResponsibility v (omitFromLedger l b) r ↔ IntrinsicPath v r b := by
  constructor
  · rintro ⟨h, path, omitted⟩
    by_cases same : h = b
    · exact same ▸ path
    · exact False.elim (omitted ⟨entireIntrinsicPathIncluded v l full r h actual path, same⟩)
  · intro path
    exact ⟨b, path, fun recorded => recorded.2 rfl⟩

/--
For a root recognized as actual by both accounts, a single-entry test distinguishes them
exactly when they disagree about a reachable basis. The two complete ledgers may differ.
-/
theorem disagreementIffDifferentBasis {other : Ledger E Q R}
    (leftFull : CompleteForSameReality v l) (rightFull : CompleteForSameReality w other)
    {r : R} (leftActual : v.actualRoot r) (rightActual : w.actualRoot r) :
    (∃ b, ¬ (StrictAlienByResponsibility v (omitFromLedger l b) r ↔
              StrictAlienByResponsibility w (omitFromLedger other b) r)) ↔
    ∃ b, ¬ (IntrinsicPath v r b ↔ IntrinsicPath w r b) := by
  simp only [omissionTest leftFull leftActual, omissionTest rightFull rightActual]

/-! ## When shared facts determine an additional claim of neutrality -/

/--
I may index theories or pairs of a theory and a root. The function facts retains the agreed
data. The proposition claim gives the reading of the additional assertion. A rule reads claim from
the shared facts exactly when any two candidates sharing their facts agree on claim. Existence here
is logical and carries no guarantee of computability or explicit definability in natural language.
-/
theorem claimFactorsIffAgreement {I F : Type} (facts : I → F) (claim : I → Prop) :
    (∃ rule : F → Prop, ∀ i, claim i ↔ rule (facts i)) ↔
    ∀ i j, facts i = facts j → (claim i ↔ claim j) := by
  constructor
  · rintro ⟨rule, reads⟩ i j same
    exact (reads i).trans (same ▸ (reads j).symm)
  · intro agree
    refine ⟨fun f => ∃ j, facts j = f ∧ claim j, ?_⟩
    intro i
    constructor
    · exact fun asserted => ⟨i, rfl, asserted⟩
    · rintro ⟨j, same, asserted⟩
      exact (agree j i same).mp asserted

/-- Two faithful readings of the same claim agree at every fact value realized by a candidate. -/
theorem readingsAgreeOnRealizedFacts {I F : Type} (facts : I → F) (claim : I → Prop)
    (p q : F → Prop) (hp : ∀ i, claim i ↔ p (facts i)) (hq : ∀ i, claim i ↔ q (facts i))
    {f : F} (realized : ∃ i, facts i = f) : p f ↔ q f := by
  obtain ⟨i, rfl⟩ := realized
  exact (hp i).symm.trans (hq i)

/-! ## The content of a claim of neutrality -/

/--
An outside basis can be traced to an omitted starting root or to a specific constitutive edge
from an included entry to an omitted one. The diagnosis applies to incomplete ledgers as well.
-/
theorem locateOmission {r : R} (outside : StrictAlienByResponsibility v l r) :
    ¬ l.includes r ∨ ∃ a h, IntrinsicPath v r a ∧ l.includes a ∧
      v.responsibility h a ∧ ¬ l.includes h := by
  obtain ⟨h, path, omitted⟩ := outside
  induction path with
  | seed => exact Or.inl omitted
  | @step a h path edge ih =>
    by_cases included : l.includes a
    · exact Or.inr ⟨a, h, path, included, edge, omitted⟩
    · exact ih included

/--
A rival supplies an outside basis using its own relation. If its steps translate into paths
in the original account and the parties agree on inclusion, that claim of neutrality conflicts with
completeness. Only a one-way translation is required.
-/
theorem neutralWithOutsideBasisExcluded {r : R} (actual : v.actualRoot r)
    (full : CompleteForSameReality v l) (toOriginal : SimulatesSteps w v)
    (Neutral : R → Prop) (meaning : Neutral r → ∃ b, IntrinsicPath w r b ∧ ¬ l.includes b) :
    ¬ Neutral r := by
  intro neutral
  obtain ⟨b, path, omitted⟩ := meaning neutral
  exact omitted (entireIntrinsicPathIncluded v l full r b actual (mapPath toOriginal path))

/--
If an account denies internality by constitutive responsibility for an actual root when an
episode occurs, it has an omission of quality, an actual root or a constitutive basis.
-/
theorem denialYieldsOmission (episode : ∃ e, v.occurs e) {r : R} (actual : v.actualRoot r)
    (denial : ¬ OnticInternalByResponsibility v l r) :
    Completeness.LostExperience v l ∨ Completeness.LostRoot v l ∨ Completeness.LostBasis v l := by
  apply Classical.byContradiction
  intro noneMissing
  exact denial (directC1 v l episode ((Completeness.completeIffNoOmission v l).mpr noneMissing) r actual)

private theorem demoComplete : CompleteForSameReality demoReality demoLedger :=
  ⟨fun _ _ => rfl, fun _ _ => True.intro, fun _ _ _ _ => True.intro⟩

/--
A complete ledger, a nontrivial path and an actual root are compatible with opposite added
classifications. Both classifications distinguish the two roots. The added predicate has no
independent rule giving it a meaning here.
-/
theorem unbridgedNeutralCanVary :
    CompleteForSameReality demoReality demoLedger ∧
    IntrinsicPath demoReality true false ∧
    OnticInternalByResponsibility demoReality demoLedger false ∧
    ¬ StrictAlienByResponsibility demoReality demoLedger false ∧
    ∃ a b : Bool → Prop, a false ∧ ¬ b false ∧ ¬ a true ∧ b true := by
  have core := fromExperienceDirect demoReality ⟨(), True.intro⟩ demoLedger demoComplete false True.intro
  exact ⟨demoComplete, pathCanContainADistinctMaker.1, core.1, core.2,
    (fun r => r = false), (fun r => r = true), rfl, by decide, by decide, rfl⟩

/--
Two accounts can disagree about a constitutive relation while sharing occurrences, qualities,
actual roots and ledger entries. Both satisfy the core in their respective realities. Removing
the same basis distinguishes their constitutive claims.
-/
theorem differentBasesCanShareCore :
    let w := withBasis demoReality (fun _ _ => False)
    CompleteForSameReality w demoLedger ∧
    (∀ r, OnticInternalByResponsibility demoReality demoLedger r ∧
          ¬ StrictAlienByResponsibility demoReality demoLedger r) ∧
    (∀ r, OnticInternalByResponsibility w demoLedger r ∧
          ¬ StrictAlienByResponsibility w demoLedger r) ∧
    StrictAlienByResponsibility demoReality (omitFromLedger demoLedger false) true ∧
    ¬ StrictAlienByResponsibility w (omitFromLedger demoLedger false) true := by
  dsimp only
  let w := withBasis demoReality (fun _ _ => False)
  have rightFull : CompleteForSameReality w demoLedger :=
    ⟨fun _ _ => rfl, fun _ _ => True.intro, fun _ _ _ _ => True.intro⟩
  have onlySelf {r h : Bool} (path : IntrinsicPath w r h) : r = h := by
    induction path with
    | seed => rfl
    | step _ edge _ => exact False.elim edge
  refine ⟨rightFull, fun r => fromExperienceDirect demoReality ⟨(), True.intro⟩ _ demoComplete r True.intro,
    fun r => fromExperienceDirect w ⟨(), True.intro⟩ _ rightFull r True.intro,
    (omissionTest demoComplete (r := true) True.intro false).mpr pathCanContainADistinctMaker.1, ?_⟩
  intro outside
  have equality := onlySelf ((omissionTest rightFull (r := true) True.intro false).mp outside)
  cases equality

end SICIInterpretation

#print axioms SICIInterpretation.mutualSimulationIffSameBases
#print axioms SICIInterpretation.readingAgrees
#print axioms SICIInterpretation.omissionTest
#print axioms SICIInterpretation.disagreementIffDifferentBasis
#print axioms SICIInterpretation.claimFactorsIffAgreement
#print axioms SICIInterpretation.readingsAgreeOnRealizedFacts
#print axioms SICIInterpretation.locateOmission
#print axioms SICIInterpretation.neutralWithOutsideBasisExcluded
#print axioms SICIInterpretation.denialYieldsOmission
#print axioms SICIInterpretation.unbridgedNeutralCanVary
#print axioms SICIInterpretation.differentBasesCanShareCore

/-!
## Direct refutations and a compatibility criterion for rival claims

Fix the reality under discussion. A claim may require or forbid any set of entries and specify
the permissible record values for each candidate episode. The first criterion is necessary and
sufficient for this class. A representation theorem then covers arbitrary ledger predicates.
Theories introducing a new ontological predicate or a different constitutive relation require
a semantic argument connecting their claims to the formal statements.

If a claim entails the negation of the core under the same reading, `excludesFamily` rules it out.
If the dispute concerns whether a formal definition expresses a philosophical concept, the two
uses of the concept need to be compared. In `primitiveStatusNotFixedByCore`, two models share the
episode, quality, actual roots and ledger. A constitutive edge is present in just one model. Both
satisfy the core, but they differ on whether a root is primitive.
-/

namespace SICIRefutation

open ExperienceCriteria ExperienceCriteria.Direct SICIInterpretation

universe u
variable {E Q R : Type} {v : Reality E Q R} {l : Ledger E Q R}

structure Requirements (E Q R : Type) where
  mustInclude : R → Prop
  mustExclude : R → Prop
  acceptsRecord : E → Option Q → Prop

def Meets (c : Requirements E Q R) (l : Ledger E Q R) : Prop :=
  (∀ r, c.mustInclude r → l.includes r) ∧
  (∀ r, c.mustExclude r → ¬ l.includes r) ∧
  ∀ e, c.acceptsRecord e (l.record e)

/-- All bases reachable from actual roots or from additional roots the rival requires the ledger to include. -/
def Forced (v : Reality E Q R) (c : Requirements E Q R) (h : R) : Prop :=
  ∃ r, (v.actualRoot r ∨ c.mustInclude r) ∧ IntrinsicPath v r h

def FitsRecord (v : Reality E Q R) (c : Requirements E Q R) (e : E) (value : Option Q) : Prop :=
  c.acceptsRecord e value ∧ (v.occurs e → value = some (v.feltAs e))

def Obstruction (v : Reality E Q R) (c : Requirements E Q R) : Prop :=
  (∃ h, c.mustExclude h ∧ Forced v c h) ∨
  ∃ e, ¬ ∃ value, FitsRecord v c e value

private theorem forcedIncluded (full : CompleteForSameReality v l) {c : Requirements E Q R}
    (meets : Meets c l) {h : R} (forced : Forced v c h) : l.includes h := by
  obtain ⟨r, start, path⟩ := forced
  have initial : l.includes r := start.elim (full.2.1 r) (meets.1 r)
  induction path with
  | seed => exact initial
  | step _ edge ih => exact full.2.2 _ _ ih edge

/--
The forward direction extracts witnesses from a satisfying ledger. The converse constructs
a ledger containing exactly the forced roots and chooses a permitted record at each episode.
The construction does not assume that the rival denies SICI.
-/
theorem compatibleIff (v : Reality E Q R) (c : Requirements E Q R) :
    (∃ l, CompleteForSameReality v l ∧ Meets c l) ↔
    (∀ h, c.mustExclude h → ¬ Forced v c h) ∧ ∀ e, ∃ value, FitsRecord v c e value := by
  constructor
  · rintro ⟨l, full, meets⟩
    exact ⟨fun h banned forced => meets.2.1 h banned (forcedIncluded full meets forced),
      fun e => ⟨l.record e, meets.2.2 e, full.1 e⟩⟩
  · rintro ⟨noConflict, records⟩
    let chosen : E → Option Q := fun e => Classical.choose (records e)
    have fits (e : E) : FitsRecord v c e (chosen e) := Classical.choose_spec (records e)
    let l : Ledger E Q R := ⟨Forced v c, chosen⟩
    refine ⟨l, ⟨fun e occurs => (fits e).2 occurs, ?_, ?_⟩,
      ⟨fun r required => ⟨r, Or.inr required, .seed⟩, noConflict, fun e => (fits e).1⟩⟩
    · exact fun r actual => ⟨r, Or.inl actual, .seed⟩
    · rintro r h ⟨start, source, path⟩ edge
      exact ⟨start, source, .step path edge⟩

/--
An obstruction rules out every complete realization. If neither kind of obstruction exists,
a complete ledger realizes all the requirements.
-/
theorem refutedIffObstruction (v : Reality E Q R) (c : Requirements E Q R) :
    (¬ ∃ l, CompleteForSameReality v l ∧ Meets c l) ↔ Obstruction v c := by
  constructor
  · intro refuted
    apply Classical.byContradiction
    intro noObstruction
    apply refuted
    apply (compatibleIff v c).mpr
    refine ⟨fun h banned required => noObstruction (Or.inl ⟨h, banned, required⟩), ?_⟩
    intro e
    exact Classical.byContradiction (fun missing => noObstruction (Or.inr ⟨e, missing⟩))
  · rintro conflict compatible
    obtain ⟨roots, records⟩ := (compatibleIff v c).mp compatible
    rcases conflict with ⟨h, banned, required⟩ | ⟨e, missing⟩
    · exact roots h banned required
    · exact missing (records e)

/--
Excluding a single entry conflicts with completeness exactly when it is reachable from some
actual root. This also covers realities with no occurring episode or no actual root.
-/
theorem singleExclusionIff (v : Reality E Q R) (b : R) :
    (¬ ∃ l, CompleteForSameReality v l ∧ ¬ l.includes b) ↔
    ∃ r, v.actualRoot r ∧ IntrinsicPath v r b := by
  let c : Requirements E Q R := ⟨fun _ => False, fun h => h = b, fun _ _ => True⟩
  have realizes : (∃ l, CompleteForSameReality v l ∧ Meets c l) ↔
      ∃ l, CompleteForSameReality v l ∧ ¬ l.includes b := by
    constructor
    · rintro ⟨l, full, meets⟩
      exact ⟨l, full, meets.2.1 b rfl⟩
    · rintro ⟨l, full, omitted⟩
      exact ⟨l, full, fun _ impossible => impossible.elim,
        fun _ equal => equal ▸ omitted, fun _ => True.intro⟩
  constructor
  · intro refuted
    have conflict := (refutedIffObstruction v c).mp (fun existsLedger => refuted (realizes.mp existsLedger))
    rcases conflict with ⟨h, equal, r, start, path⟩ | ⟨e, missing⟩
    · change h = b at equal
      exact ⟨r, start.elim id False.elim, equal ▸ path⟩
    · exact False.elim (missing ⟨some (v.feltAs e), True.intro, fun _ => rfl⟩)
  · rintro ⟨r, actual, path⟩ ⟨l, full, omitted⟩
    exact omitted (entireIntrinsicPathIncluded v l full r b actual path)

/-- Simultaneous refutation of an arbitrary family. Each candidate can have its own witness of conflict. -/
theorem allRefutedIffObstructions {I : Type u} (v : Reality E Q R) (c : I → Requirements E Q R) :
    (¬ ∃ i l, CompleteForSameReality v l ∧ Meets (c i) l) ↔ ∀ i, Obstruction v (c i) := by
  constructor
  · intro excluded i
    apply (refutedIffObstruction v (c i)).mp
    exact fun ⟨l, full, meets⟩ => excluded ⟨i, l, full, meets⟩
  · rintro conflicts ⟨i, l, full, meets⟩
    exact (refutedIffObstruction v (c i)).mpr (conflicts i) ⟨l, full, meets⟩

/--
A complete ledger has two free parameters: extra roots and records for episodes that do not
occur. Closing under constitution and recording the actual qualities produces a complete ledger
for every choice of parameters. Several choices can represent the same ledger.
-/
noncomputable def generatedLedger (v : Reality E Q R) (extra : R → Prop)
    (otherRecord : E → Option Q) : Ledger E Q R := by
  classical
  exact ⟨fun h => ∃ r, (v.actualRoot r ∨ extra r) ∧ IntrinsicPath v r h,
    fun e => if v.occurs e then some (v.feltAs e) else otherRecord e⟩

theorem generatedIsComplete (v : Reality E Q R) (extra : R → Prop) (otherRecord : E → Option Q) :
    CompleteForSameReality v (generatedLedger v extra otherRecord) := by
  refine ⟨?_, fun r actual => ⟨r, Or.inl actual, .seed⟩, ?_⟩
  · intro e he
    simp [RetainsSpecificity, generatedLedger, he]
  · rintro r h ⟨start, source, path⟩ edge
    exact ⟨start, source, .step path edge⟩

theorem completeIffGenerated (v : Reality E Q R) (l : Ledger E Q R) :
    CompleteForSameReality v l ↔
      ∃ extra otherRecord, generatedLedger v extra otherRecord = l := by
  constructor
  · intro full
    let g := generatedLedger v l.includes l.record
    have sameRoots : g.includes = l.includes := by
      funext h
      apply propext
      constructor
      · rintro ⟨r, start, path⟩
        have initial := start.elim (full.2.1 r) id
        induction path with
        | seed => exact initial
        | step _ edge ih => exact full.2.2 _ _ ih edge
      · exact fun included => ⟨h, Or.inr included, .seed⟩
    have sameRecord : g.record = l.record := by
      funext e
      by_cases he : v.occurs e
      · simpa [g, generatedLedger, he] using (full.1 e he).symm
      · simp [g, generatedLedger, he]
    refine ⟨l.includes, l.record, ?_⟩
    calc
      g = Ledger.mk g.includes g.record := rfl
      _ = Ledger.mk l.includes l.record := by rw [sameRoots, sameRecord]
      _ = l := rfl
  · rintro ⟨extra, otherRecord, rfl⟩
    exact generatedIsComplete v extra otherRecord

/--
This applies to arbitrary ledger predicates, including cross-episode constraints, disjunction
and quantification. One satisfying parameter choice supplies a countermodel to universal exclusion.
The theorem neither assumes finiteness nor gives a decision procedure for arbitrary predicates.
-/
theorem arbitraryClaimRefutedIff (v : Reality E Q R) (claim : Ledger E Q R → Prop) :
    (¬ ∃ l, CompleteForSameReality v l ∧ claim l) ↔
      ∀ extra otherRecord, ¬ claim (generatedLedger v extra otherRecord) := by
  constructor
  · exact fun excluded extra rec holds => excluded ⟨_, generatedIsComplete v extra rec, holds⟩
  · rintro failure ⟨l, full, holds⟩
    obtain ⟨extra, rec, rfl⟩ := (completeIffGenerated v l).mp full
    exact failure extra rec holds

/-- Given an occurrence and a complete account, every candidate entailing a denial of the core is excluded. -/
theorem excludesFamily {I : Type u} (v : Reality E Q R) (l : Ledger E Q R)
    (episode : ∃ e, v.occurs e) (full : CompleteForSameReality v l) (claim : I → Prop)
    (commitment : ∀ i, claim i → ∃ r, v.actualRoot r ∧
      (¬ OnticInternalByResponsibility v l r ∨ StrictAlienByResponsibility v l r)) :
    ¬ ∃ i, claim i := by
  rintro ⟨i, accepted⟩
  obtain ⟨r, actual, challenge⟩ := commitment i accepted
  have established := fromExperienceDirect v episode l full r actual
  exact challenge.elim (fun deny => deny established.1) established.2

/-- A rival can state its commitments in its own relation. One-way translation of its steps suffices. -/
theorem excludesRivalFamily {I : Type u} (v : Reality E Q R) (l : Ledger E Q R)
    (full : CompleteForSameReality v l) (rival : I → Reality E Q R) (claim : I → Prop)
    (steps : ∀ i, SimulatesSteps (rival i) v)
    (meaning : ∀ i, claim i → ∃ r b, v.actualRoot r ∧ IntrinsicPath (rival i) r b ∧ ¬ l.includes b) :
    ¬ ∃ i, claim i := by
  rintro ⟨i, accepted⟩
  obtain ⟨r, b, actual, path, omitted⟩ := meaning i accepted
  exact neutralWithOutsideBasisExcluded actual full (steps i) (fun _ => claim i)
    (fun _ => ⟨b, path, omitted⟩) accepted

/-! ## Four direct refutations -/

theorem experiencedDenialRefutesNoExperience (m : ExperienceOnly.Model) :
    ¬ (Nonempty (ExperienceOnly.Presented m) ∧ ¬ ExperienceOnly.ExperienceFact m) :=
  fun ⟨presented, denial⟩ => denial ((ExperienceOnly.presentedNonemptyIffExperience m).mp presented)

theorem wrongFeelRefutesCompleteness (v : Reality E Q R) (l : Ledger E Q R) {e : E} {q : Q}
    (actual : v.occurs e) (recorded : l.record e = some q) (wrong : q ≠ v.feltAs e) :
    ¬ CompleteForSameReality v l := by
  intro full
  exact wrong (Option.some.inj (recorded.symm.trans (full.1 e actual)))

/-- The countermodel satisfies persistence without an episode and has a real tie to experience.
It therefore refutes the proposed universal implication. -/
theorem persistenceDoesNotImplyAbsoluteIndependence :
    ¬ (∀ (S X E : Type) (existsBasis : S → X → Prop) (occurs : S → E → Prop)
        (qualified : S → Prop) (tie : S → X → E → Prop) (x : X) (e : E),
        (∃ s, existsBasis s x ∧ ¬ occurs s e) →
        IndependenceScope.AbsolutelyUnrelated qualified tie x) := by
  intro rule
  obtain ⟨_, persists, _, _, linked⟩ := IndependenceScope.episodeIndependentButNotAbsolutelyUnrelated
  exact linked (rule Bool Unit Unit IndependenceScope.ExistsBasis IndependenceScope.Episode
    IndependenceScope.Reviewed IndependenceScope.Tie () () persists)

theorem noDerivedLawRepairsCollision {P : Type} (profile : E → P) (feel : E → Q)
    (collision : LawQuality.HasQualitativeCollision profile feel) :
    ¬ ∃ (L : Type u) (law : P → L) (predict : P × L → Q),
      ∀ e, predict (profile e, law (profile e)) = feel e := by
  rintro ⟨_, law, predict, correct⟩
  obtain ⟨a, b, same, different⟩ := collision
  exact different ((correct a).symm.trans ((congrArg (fun p => predict (p, law p)) same).trans (correct b)))

/-! ## A countermodel checking the scope of the conclusion -/

/--
The assertion that a root has no distinct, deeper immediate basis has structural content.
Two relations on the same occurrences, qualities, actual roots and ledger give opposite verdicts
while preserving the core. This predicate expresses primitivity. Relating it to neutrality would
require an additional semantic argument.
-/
def PrimitiveAt (v : Reality E Q R) (r : R) : Prop :=
  ¬ ∃ h, h ≠ r ∧ v.responsibility h r

theorem primitiveStatusNotFixedByCore :
    let w := withBasis demoReality (fun _ _ => False)
    (∃ e, demoReality.occurs e) ∧ PrimitiveAt w true ∧ ¬ PrimitiveAt demoReality true ∧
    (∀ r, OnticInternalByResponsibility demoReality demoLedger r ∧
          ¬ StrictAlienByResponsibility demoReality demoLedger r) ∧
    (∀ r, OnticInternalByResponsibility w demoLedger r ∧
          ¬ StrictAlienByResponsibility w demoLedger r) := by
  dsimp only
  obtain ⟨_, left, right, _, _⟩ := differentBasesCanShareCore
  exact ⟨⟨(), True.intro⟩, fun ⟨_, _, edge⟩ => edge,
    fun primitive => primitive ⟨false, by decide, rfl, rfl⟩, left, right⟩

end SICIRefutation

#print axioms SICIRefutation.compatibleIff
#print axioms SICIRefutation.refutedIffObstruction
#print axioms SICIRefutation.singleExclusionIff
#print axioms SICIRefutation.allRefutedIffObstructions
#print axioms SICIRefutation.generatedIsComplete
#print axioms SICIRefutation.completeIffGenerated
#print axioms SICIRefutation.arbitraryClaimRefutedIff
#print axioms SICIRefutation.excludesFamily
#print axioms SICIRefutation.excludesRivalFamily
#print axioms SICIRefutation.experiencedDenialRefutesNoExperience
#print axioms SICIRefutation.wrongFeelRefutesCompleteness
#print axioms SICIRefutation.persistenceDoesNotImplyAbsoluteIndependence
#print axioms SICIRefutation.noDerivedLawRepairsCollision
#print axioms SICIRefutation.primitiveStatusNotFixedByCore
