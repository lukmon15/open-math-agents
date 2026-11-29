import BlowupCancel
import TwinMatching

namespace GraphIsoResearch.SwitchedFiberRecovery

open TwinMatching

/-- Independent matching choices in the fibers do not affect recovery of the
underlying finite graph, provided each tag has a third distinct tag. -/
theorem recover {V W I : Type*} [Fintype V] [Fintype W] [Fintype I] [Nonempty I]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (s t : I → I) (is : Function.Involutive s) (it : Function.Involutive t)
    (fs : ∀ a, s a ≠ a) (ft : ∀ a, t a ≠ a)
    (thirds : ∀ a, ∃ c, c ≠ a ∧ c ≠ s a)
    (thirdt : ∀ a, ∃ c, c ≠ a ∧ c ≠ t a)
    (e : decorated G s is fs ≃g decorated H t it ft) : Nonempty (G ≃g H) := by
  have q := trimIso e
  rw [trim_decorated G s is fs thirds, trim_decorated H t it ft thirdt] at q
  exact BlowupCancel.cancel_tag q

end GraphIsoResearch.SwitchedFiberRecovery
