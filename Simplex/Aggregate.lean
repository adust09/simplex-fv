import Simplex.Safety.Theorem3_1
import Simplex.Complexity.Lemma3_7

set_option autoImplicit false

namespace Simplex

/-!
# Aggregate certificates (threshold-signature improvement)

Models the standard threshold-signature / BLS-aggregation optimization of
Simplex: instead of every process flooding its `⌈2n/3⌉`-quorum of individual
vote messages (the `O(n²)` baseline of Lemma 3.7's accounting), votes are sent
to an aggregator, combined into a **single constant-size certificate**, and only
the certificate is multicast — `O(n)` total communication per height.

Two halves, mirroring the repo's split:

* **Safety transfer** — `CertScheme` is the aggregation scheme as an *interface
  structure* (hypothesis threading, not an axiom, matching the guarded-
  idealization style of `Simplex/Axioms.lean`): certificate soundness says a
  valid certificate implies the underlying `⌈2n/3⌉`-quorum of seen votes exists.
  Then certificate-notarization literally *is* `ChainView.Notarized`, so
  Theorem 3.1 applies verbatim (`cert_safety`) — the quorum-intersection lemma
  is reused unchanged, no safety proof is duplicated.
* **Communication complexity** — `AggregateComplexity` extends the Lemma 3.7
  multicast model with a size weight `msgSize`; in aggregate mode every
  multicast message (propose / vote / notarization cert / finalize cert) is
  constant-size, giving total weighted cost `≤ 4·n` per height
  (`aggregate_total_cost_linear`), versus the flooding baseline where a single
  quorum-carrying relay already costs `≥ ⌈2n/3⌉` per process
  (`flooding_total_quadratic`).
-/

/-- **Aggregate certificate scheme** (e.g. BLS threshold aggregation) as an
    abstract interface structure, in the repo's guarded-idealization style.
    A `Cert` value type is not needed at this level of abstraction: what the
    safety argument consumes is only the *predicate* "a valid notarization
    (resp. finalization) certificate for `b` (resp. `h`) exists in honest view",
    plus:

    - **soundness** (`notar_sound` / `final_sound`): a valid certificate can only
      be assembled from `⌈2n/3⌉` valid signature shares, so it *implies* the
      underlying quorum of seen votes. This is exactly the unforgeability of the
      threshold scheme, stated as an interface hypothesis — the aggregate-mode
      analogue of how `Simplex/Axioms.lean` idealizes plain signatures (but as a
      structure field, not a new axiom).
    - **completeness** (`notar_complete` / `final_complete`): a quorum of seen
      votes suffices to aggregate a certificate (correctness of aggregation).

    A concrete instantiation over an operational model would *construct* a
    `CertScheme` without changing any theorem statement. -/
structure CertScheme {n : Nat} (cv : ChainView n) (e : Execution n) where
  /-- A valid notarization certificate for block `b` is in honest view. -/
  NotarCert : Block → Prop
  /-- A valid finalization certificate for height `h` is in honest view. -/
  FinalCert : Nat → Prop
  /-- Certificate soundness: a notarization certificate implies its quorum. -/
  notar_sound : ∀ b, NotarCert b →
    ∃ Q : Finset (Process n),
      quorumThreshold n ≤ Q.card ∧ ∀ p ∈ Q, e.SeenByHonest p (cv.voteMsg b)
  /-- Certificate soundness: a finalization certificate implies its quorum. -/
  final_sound : ∀ h, FinalCert h →
    ∃ Q : Finset (Process n),
      quorumThreshold n ≤ Q.card ∧ ∀ p ∈ Q, e.SeenByHonest p (cv.finalizeMsg h)
  /-- Aggregation completeness: a quorum of seen votes yields a certificate. -/
  notar_complete : ∀ (b : Block) (Q : Finset (Process n)),
    quorumThreshold n ≤ Q.card → (∀ p ∈ Q, e.SeenByHonest p (cv.voteMsg b)) →
    NotarCert b
  /-- Aggregation completeness: a quorum of seen finalize messages yields a
      certificate. -/
  final_complete : ∀ (h : Nat) (Q : Finset (Process n)),
    quorumThreshold n ≤ Q.card → (∀ p ∈ Q, e.SeenByHonest p (cv.finalizeMsg h)) →
    FinalCert h

namespace CertScheme

variable {n : Nat} {cv : ChainView n} {e : Execution n}

/-- A certificate-notarized block is notarized in the original (vote-quorum)
    sense: soundness hands back exactly the existential of
    `ChainView.Notarized`. -/
theorem notarized_of_cert (cs : CertScheme cv e) {b : Block}
    (hc : cs.NotarCert b) : cv.Notarized e b :=
  cs.notar_sound b hc

/-- A certificate-finalized height is finalized in the original sense. -/
theorem finalized_of_cert (cs : CertScheme cv e) {h : Nat}
    (hc : cs.FinalCert h) : cv.Finalized e h :=
  cs.final_sound h hc

/-- Conversely, a notarized block admits a certificate (completeness), so the
    two notions coincide under a `CertScheme`. -/
theorem cert_of_notarized (cs : CertScheme cv e) {b : Block}
    (hn : cv.Notarized e b) : cs.NotarCert b := by
  obtain ⟨Q, hQ, hseen⟩ := hn
  exact cs.notar_complete b Q hQ hseen

/-- A finalized height admits a certificate (completeness). -/
theorem cert_of_finalized (cs : CertScheme cv e) {h : Nat}
    (hf : cv.Finalized e h) : cs.FinalCert h := by
  obtain ⟨Q, hQ, hseen⟩ := hf
  exact cs.final_complete h Q hQ hseen

/-- **Safety of aggregate-certificate Simplex.** The Theorem 3.1 consistency
    conclusion holds verbatim for certificate-notarized/finalized chains: any
    two logs whose certificates are in honest view are prefix-comparable.

    The proof is *free*: `notarized_of_cert` / `finalized_of_cert` translate the
    certificate hypotheses into the original quorum hypotheses, and the existing
    `theorem_3_1_consistency` (hence the unchanged `quorum_intersect_honest`)
    does everything else. No part of the safety argument is duplicated. -/
theorem cert_safety {f : Nat} (cs : CertScheme cv e)
    (hvalid : ValidExecution e) (hf : 3 * f < n)
    (honest : Finset (Process n)) (hHonest : ∀ p, p ∈ honest ↔ e.Honest p)
    (hcorrupt : honestᶜ.card ≤ f) (laws : cv.Laws e)
    (top top' : Block)
    (hfin : cs.FinalCert (cv.height top)) (hfin' : cs.FinalCert (cv.height top'))
    (hnotar : cs.NotarCert top) (hnotar' : cs.NotarCert top') :
    LogPrefix (cv.logOf top) (cv.logOf top') ∨
      LogPrefix (cv.logOf top') (cv.logOf top) :=
  theorem_3_1_consistency cv e hvalid hf honest hHonest hcorrupt laws top top'
    (cs.finalized_of_cert hfin) (cs.finalized_of_cert hfin')
    (cs.notarized_of_cert hnotar) (cs.notarized_of_cert hnotar')

end CertScheme

/-- **Aggregate-mode multicast model.** Extends the Lemma 3.7 `MessageComplexity`
    interface with a size weight `msgSize` (in units of one signature/certificate;
    a constant-size message weighs `≤ 1`). In aggregate mode the four
    per-iteration categories are reinterpreted as:

    - `0` — the propose message;
    - `1` — the process's single vote share (sent toward the aggregator);
    - `2` — the aggregated notarization certificate;
    - `3` — the aggregated finalization certificate.

    The point of the optimization is that category `3` of the baseline (the
    relay of a notarized blockchain, carrying a full `⌈2n/3⌉`-quorum of vote
    signatures, hence weight `≥ ⌈2n/3⌉`) is replaced by a certificate of
    weight `≤ 1`. -/
structure AggregateComplexity (n : Nat) extends MessageComplexity n where
  /-- Size of a message, in units of one signature/certificate. -/
  msgSize : Message → Nat

namespace AggregateComplexity

variable {n : Nat}

/-- Aggregate-mode laws: the baseline `at_most_one`-per-category law of
    Lemma 3.7 (inherited), plus the aggregation guarantee that every multicast
    message is **constant-size** — a single signature or a single aggregate
    certificate, never a set of `n` votes. -/
structure Laws (ac : AggregateComplexity n) (e : Execution n) : Prop
    extends MessageComplexity.Laws ac.toMessageComplexity e where
  const_size : ∀ (p : Process n) (h : Nat) (m : Message), e.Honest p →
    m ∈ ac.multicast p h → ac.msgSize m ≤ 1

/-- The `msgSize`-weighted communication cost of process `p` in iteration `h`. -/
def cost (ac : AggregateComplexity n) (p : Process n) (h : Nat) : Nat :=
  ∑ m ∈ ac.multicast p h, ac.msgSize m

/-- Lemma 3.7 transfers unchanged: an honest process still multicasts at most 4
    messages per iteration in aggregate mode. -/
theorem multicast_card_le_four (ac : AggregateComplexity n) (e : Execution n)
    (laws : ac.Laws e) (p : Process n) (h : Nat) (hp : e.Honest p) :
    (ac.multicast p h).card ≤ 4 :=
  MessageComplexity.lemma_3_7 ac.toMessageComplexity e laws.toLaws p h hp

/-- **Per-process cost bound.** At most 4 messages (Lemma 3.7), each of
    constant size, so the weighted cost per honest process per iteration is
    `≤ 4`. -/
theorem cost_le_four (ac : AggregateComplexity n) (e : Execution n)
    (laws : ac.Laws e) (p : Process n) (h : Nat) (hp : e.Honest p) :
    ac.cost p h ≤ 4 := by
  calc ac.cost p h
      ≤ ∑ _m ∈ ac.multicast p h, 1 :=
        Finset.sum_le_sum (fun m hm => laws.const_size p h m hp hm)
    _ = (ac.multicast p h).card := by simp
    _ ≤ 4 := multicast_card_le_four ac e laws p h hp

/-- **Headline linear bound (aggregate mode is `O(n)`).** Summing the
    per-process bound over the honest processes, the total weighted
    communication cost per iteration is at most `4 · n` — linear in `n` with the
    explicit constant `c = 4` (in units of one signature/certificate). Contrast
    with `flooding_total_quadratic` below for the `O(n²)` baseline reading. -/
theorem aggregate_total_cost_linear (ac : AggregateComplexity n) (e : Execution n)
    (laws : ac.Laws e) (h : Nat)
    (honest : Finset (Process n)) (hHonest : ∀ p ∈ honest, e.Honest p) :
    ∑ p ∈ honest, ac.cost p h ≤ 4 * n := by
  have hcard : honest.card ≤ n := by
    have := Finset.card_le_univ honest
    simpa [Finset.card_fin] using this
  calc ∑ p ∈ honest, ac.cost p h
      ≤ ∑ _p ∈ honest, 4 :=
        Finset.sum_le_sum (fun p hp => cost_le_four ac e laws p h (hHonest p hp))
    _ = honest.card * 4 := Finset.sum_const_nat (fun _ _ => rfl)
    _ ≤ n * 4 := Nat.mul_le_mul_right 4 hcard
    _ = 4 * n := Nat.mul_comm n 4

end AggregateComplexity

/-- **Baseline contrast (vote flooding is `Ω(n·⌈2n/3⌉) = Ω(n²)`).** In the
    unaggregated protocol, the category-3 message of Lemma 3.7 is the relay of a
    notarized blockchain, which carries a full `⌈2n/3⌉`-quorum of individual
    vote signatures — weight `≥ ⌈2n/3⌉` under the same `msgSize` accounting. So
    if each process in a set `R` (in a good iteration: all honest processes,
    `|R| = Θ(n)`) multicasts one such relay, the total weighted cost is already
    `≥ |R| · ⌈2n/3⌉`, the quadratic term the certificate scheme removes. Stated
    over the baseline `MessageComplexity` with an arbitrary size weight; the
    quorum-size premise `hrelay` is where "a relay carries `⌈2n/3⌉` votes"
    enters. -/
theorem flooding_total_quadratic {n : Nat}
    (mc : MessageComplexity n) (msgSize : Message → Nat)
    (h : Nat) (R : Finset (Process n))
    (hrelay : ∀ p ∈ R, ∃ m ∈ mc.multicast p h, quorumThreshold n ≤ msgSize m) :
    R.card * quorumThreshold n ≤ ∑ p ∈ R, ∑ m ∈ mc.multicast p h, msgSize m := by
  calc R.card * quorumThreshold n
      = ∑ _p ∈ R, quorumThreshold n :=
        (Finset.sum_const_nat (fun _ _ => rfl)).symm
    _ ≤ ∑ p ∈ R, ∑ m ∈ mc.multicast p h, msgSize m := by
        refine Finset.sum_le_sum (fun p hp => ?_)
        obtain ⟨m, hm, hsize⟩ := hrelay p hp
        exact le_trans hsize
          (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hm)

end Simplex
