module

public import MixRoster

/-
Coverage and evaluation for a group of prefixes.
-/

@[expose] public section
set_option autoImplicit false

namespace Moments.Sharp.Table
open Arc Fifth
set_option maxHeartbeats 14000000
set_option maxRecDepth 16000

theorem old1 : Moments.Sharp.next plan ⟨false,false,plus⟩ = true := by decide +kernel
theorem run1w1 : overFrame (compact plan guide reply) ⟨false,false,plus⟩ ⟨false,gap,gap⟩ = true := by decide +kernel
theorem run1w2 : overFrame (compact plan guide reply) ⟨false,false,plus⟩ ⟨false,gap,plus⟩ = true := by decide +kernel
theorem run1w3 : overFrame (compact plan guide reply) ⟨false,false,plus⟩ ⟨false,gap,minus⟩ = true := by decide +kernel
theorem run1w4 : overFrame (compact plan guide reply) ⟨false,false,plus⟩ ⟨false,plus,gap⟩ = true := by decide +kernel
theorem run1w5 : overFrame (compact plan guide reply) ⟨false,false,plus⟩ ⟨false,plus,plus⟩ = true := by decide +kernel
theorem run1w6 : overFrame (compact plan guide reply) ⟨false,false,plus⟩ ⟨false,plus,minus⟩ = true := by decide +kernel
theorem run1w7 : overFrame (compact plan guide reply) ⟨false,false,plus⟩ ⟨false,minus,gap⟩ = true := by decide +kernel
theorem run1w8 : overFrame (compact plan guide reply) ⟨false,false,plus⟩ ⟨false,minus,plus⟩ = true := by decide +kernel
theorem run1w9 : overFrame (compact plan guide reply) ⟨false,false,plus⟩ ⟨false,minus,minus⟩ = true := by decide +kernel
theorem run1w10 : overFrame (compact plan guide reply) ⟨false,false,plus⟩ ⟨true,gap,gap⟩ = true := by decide +kernel
theorem run1w11 : overFrame (compact plan guide reply) ⟨false,false,plus⟩ ⟨true,gap,plus⟩ = true := by decide +kernel
theorem run1w12 : overFrame (compact plan guide reply) ⟨false,false,plus⟩ ⟨true,gap,minus⟩ = true := by decide +kernel
theorem run1w13 : overFrame (compact plan guide reply) ⟨false,false,plus⟩ ⟨true,plus,gap⟩ = true := by decide +kernel
theorem run1w14 : overFrame (compact plan guide reply) ⟨false,false,plus⟩ ⟨true,plus,plus⟩ = true := by decide +kernel
theorem run1w15 : overFrame (compact plan guide reply) ⟨false,false,plus⟩ ⟨true,plus,minus⟩ = true := by decide +kernel
theorem run1w16 : overFrame (compact plan guide reply) ⟨false,false,plus⟩ ⟨true,minus,gap⟩ = true := by decide +kernel
theorem run1w17 : overFrame (compact plan guide reply) ⟨false,false,plus⟩ ⟨true,minus,plus⟩ = true := by decide +kernel
theorem run1w18 : overFrame (compact plan guide reply) ⟨false,false,plus⟩ ⟨true,minus,minus⟩ = true := by decide +kernel
theorem tests1 (j : Leaf) : overFrame (compact plan guide reply) ⟨false,false,plus⟩ j = true := by
  obtain ⟨r,b,d⟩ := j
  cases r <;> cases b <;> cases d
  · exact run1w1
  · exact run1w2
  · exact run1w3
  · exact run1w4
  · exact run1w5
  · exact run1w6
  · exact run1w7
  · exact run1w8
  · exact run1w9
  · exact run1w10
  · exact run1w11
  · exact run1w12
  · exact run1w13
  · exact run1w14
  · exact run1w15
  · exact run1w16
  · exact run1w17
  · exact run1w18
end Moments.Sharp.Table

namespace Moments.Sharp.Table
open Arc Fifth
set_option maxHeartbeats 14000000
set_option maxRecDepth 16000

theorem old4 : Moments.Sharp.next plan ⟨false,true,plus⟩ = true := by decide +kernel
theorem run4w1 : overFrame (compact plan guide reply) ⟨false,true,plus⟩ ⟨false,gap,gap⟩ = true := by decide +kernel
theorem run4w2 : overFrame (compact plan guide reply) ⟨false,true,plus⟩ ⟨false,gap,plus⟩ = true := by decide +kernel
theorem run4w3 : overFrame (compact plan guide reply) ⟨false,true,plus⟩ ⟨false,gap,minus⟩ = true := by decide +kernel
theorem run4w4 : overFrame (compact plan guide reply) ⟨false,true,plus⟩ ⟨false,plus,gap⟩ = true := by decide +kernel
theorem run4w5 : overFrame (compact plan guide reply) ⟨false,true,plus⟩ ⟨false,plus,plus⟩ = true := by decide +kernel
theorem run4w6 : overFrame (compact plan guide reply) ⟨false,true,plus⟩ ⟨false,plus,minus⟩ = true := by decide +kernel
theorem run4w7 : overFrame (compact plan guide reply) ⟨false,true,plus⟩ ⟨false,minus,gap⟩ = true := by decide +kernel
theorem run4w8 : overFrame (compact plan guide reply) ⟨false,true,plus⟩ ⟨false,minus,plus⟩ = true := by decide +kernel
theorem run4w9 : overFrame (compact plan guide reply) ⟨false,true,plus⟩ ⟨false,minus,minus⟩ = true := by decide +kernel
theorem run4w10 : overFrame (compact plan guide reply) ⟨false,true,plus⟩ ⟨true,gap,gap⟩ = true := by decide +kernel
theorem run4w11 : overFrame (compact plan guide reply) ⟨false,true,plus⟩ ⟨true,gap,plus⟩ = true := by decide +kernel
theorem run4w12 : overFrame (compact plan guide reply) ⟨false,true,plus⟩ ⟨true,gap,minus⟩ = true := by decide +kernel
theorem run4w13 : overFrame (compact plan guide reply) ⟨false,true,plus⟩ ⟨true,plus,gap⟩ = true := by decide +kernel
theorem run4w14 : overFrame (compact plan guide reply) ⟨false,true,plus⟩ ⟨true,plus,plus⟩ = true := by decide +kernel
theorem run4w15 : overFrame (compact plan guide reply) ⟨false,true,plus⟩ ⟨true,plus,minus⟩ = true := by decide +kernel
theorem run4w16 : overFrame (compact plan guide reply) ⟨false,true,plus⟩ ⟨true,minus,gap⟩ = true := by decide +kernel
theorem run4w17 : overFrame (compact plan guide reply) ⟨false,true,plus⟩ ⟨true,minus,plus⟩ = true := by decide +kernel
theorem run4w18 : overFrame (compact plan guide reply) ⟨false,true,plus⟩ ⟨true,minus,minus⟩ = true := by decide +kernel
theorem tests4 (j : Leaf) : overFrame (compact plan guide reply) ⟨false,true,plus⟩ j = true := by
  obtain ⟨r,b,d⟩ := j
  cases r <;> cases b <;> cases d
  · exact run4w1
  · exact run4w2
  · exact run4w3
  · exact run4w4
  · exact run4w5
  · exact run4w6
  · exact run4w7
  · exact run4w8
  · exact run4w9
  · exact run4w10
  · exact run4w11
  · exact run4w12
  · exact run4w13
  · exact run4w14
  · exact run4w15
  · exact run4w16
  · exact run4w17
  · exact run4w18
end Moments.Sharp.Table

namespace Moments.Sharp.Table
open Arc Fifth
set_option maxHeartbeats 14000000
set_option maxRecDepth 16000

theorem old7 : Moments.Sharp.next plan ⟨true,false,plus⟩ = true := by decide +kernel
theorem run7w1 : overFrame (compact plan guide reply) ⟨true,false,plus⟩ ⟨false,gap,gap⟩ = true := by decide +kernel
theorem run7w2 : overFrame (compact plan guide reply) ⟨true,false,plus⟩ ⟨false,gap,plus⟩ = true := by decide +kernel
theorem run7w3 : overFrame (compact plan guide reply) ⟨true,false,plus⟩ ⟨false,gap,minus⟩ = true := by decide +kernel
theorem run7w4 : overFrame (compact plan guide reply) ⟨true,false,plus⟩ ⟨false,plus,gap⟩ = true := by decide +kernel
theorem run7w5 : overFrame (compact plan guide reply) ⟨true,false,plus⟩ ⟨false,plus,plus⟩ = true := by decide +kernel
theorem run7w6 : overFrame (compact plan guide reply) ⟨true,false,plus⟩ ⟨false,plus,minus⟩ = true := by decide +kernel
theorem run7w7 : overFrame (compact plan guide reply) ⟨true,false,plus⟩ ⟨false,minus,gap⟩ = true := by decide +kernel
theorem run7w8 : overFrame (compact plan guide reply) ⟨true,false,plus⟩ ⟨false,minus,plus⟩ = true := by decide +kernel
theorem run7w9 : overFrame (compact plan guide reply) ⟨true,false,plus⟩ ⟨false,minus,minus⟩ = true := by decide +kernel
theorem run7w10 : overFrame (compact plan guide reply) ⟨true,false,plus⟩ ⟨true,gap,gap⟩ = true := by decide +kernel
theorem run7w11 : overFrame (compact plan guide reply) ⟨true,false,plus⟩ ⟨true,gap,plus⟩ = true := by decide +kernel
theorem run7w12 : overFrame (compact plan guide reply) ⟨true,false,plus⟩ ⟨true,gap,minus⟩ = true := by decide +kernel
theorem run7w13 : overFrame (compact plan guide reply) ⟨true,false,plus⟩ ⟨true,plus,gap⟩ = true := by decide +kernel
theorem run7w14 : overFrame (compact plan guide reply) ⟨true,false,plus⟩ ⟨true,plus,plus⟩ = true := by decide +kernel
theorem run7w15 : overFrame (compact plan guide reply) ⟨true,false,plus⟩ ⟨true,plus,minus⟩ = true := by decide +kernel
theorem run7w16 : overFrame (compact plan guide reply) ⟨true,false,plus⟩ ⟨true,minus,gap⟩ = true := by decide +kernel
theorem run7w17 : overFrame (compact plan guide reply) ⟨true,false,plus⟩ ⟨true,minus,plus⟩ = true := by decide +kernel
theorem run7w18 : overFrame (compact plan guide reply) ⟨true,false,plus⟩ ⟨true,minus,minus⟩ = true := by decide +kernel
theorem tests7 (j : Leaf) : overFrame (compact plan guide reply) ⟨true,false,plus⟩ j = true := by
  obtain ⟨r,b,d⟩ := j
  cases r <;> cases b <;> cases d
  · exact run7w1
  · exact run7w2
  · exact run7w3
  · exact run7w4
  · exact run7w5
  · exact run7w6
  · exact run7w7
  · exact run7w8
  · exact run7w9
  · exact run7w10
  · exact run7w11
  · exact run7w12
  · exact run7w13
  · exact run7w14
  · exact run7w15
  · exact run7w16
  · exact run7w17
  · exact run7w18
end Moments.Sharp.Table

namespace Moments.Sharp.Table
open Arc Fifth
set_option maxHeartbeats 14000000
set_option maxRecDepth 16000

theorem old10 : Moments.Sharp.next plan ⟨true,true,plus⟩ = true := by decide +kernel
theorem run10w1 : overFrame (compact plan guide reply) ⟨true,true,plus⟩ ⟨false,gap,gap⟩ = true := by decide +kernel
theorem run10w2 : overFrame (compact plan guide reply) ⟨true,true,plus⟩ ⟨false,gap,plus⟩ = true := by decide +kernel
theorem run10w3 : overFrame (compact plan guide reply) ⟨true,true,plus⟩ ⟨false,gap,minus⟩ = true := by decide +kernel
theorem run10w4 : overFrame (compact plan guide reply) ⟨true,true,plus⟩ ⟨false,plus,gap⟩ = true := by decide +kernel
theorem run10w5 : overFrame (compact plan guide reply) ⟨true,true,plus⟩ ⟨false,plus,plus⟩ = true := by decide +kernel
theorem run10w6 : overFrame (compact plan guide reply) ⟨true,true,plus⟩ ⟨false,plus,minus⟩ = true := by decide +kernel
theorem run10w7 : overFrame (compact plan guide reply) ⟨true,true,plus⟩ ⟨false,minus,gap⟩ = true := by decide +kernel
theorem run10w8 : overFrame (compact plan guide reply) ⟨true,true,plus⟩ ⟨false,minus,plus⟩ = true := by decide +kernel
theorem run10w9 : overFrame (compact plan guide reply) ⟨true,true,plus⟩ ⟨false,minus,minus⟩ = true := by decide +kernel
theorem run10w10 : overFrame (compact plan guide reply) ⟨true,true,plus⟩ ⟨true,gap,gap⟩ = true := by decide +kernel
theorem run10w11 : overFrame (compact plan guide reply) ⟨true,true,plus⟩ ⟨true,gap,plus⟩ = true := by decide +kernel
theorem run10w12 : overFrame (compact plan guide reply) ⟨true,true,plus⟩ ⟨true,gap,minus⟩ = true := by decide +kernel
theorem run10w13 : overFrame (compact plan guide reply) ⟨true,true,plus⟩ ⟨true,plus,gap⟩ = true := by decide +kernel
theorem run10w14 : overFrame (compact plan guide reply) ⟨true,true,plus⟩ ⟨true,plus,plus⟩ = true := by decide +kernel
theorem run10w15 : overFrame (compact plan guide reply) ⟨true,true,plus⟩ ⟨true,plus,minus⟩ = true := by decide +kernel
theorem run10w16 : overFrame (compact plan guide reply) ⟨true,true,plus⟩ ⟨true,minus,gap⟩ = true := by decide +kernel
theorem run10w17 : overFrame (compact plan guide reply) ⟨true,true,plus⟩ ⟨true,minus,plus⟩ = true := by decide +kernel
theorem run10w18 : overFrame (compact plan guide reply) ⟨true,true,plus⟩ ⟨true,minus,minus⟩ = true := by decide +kernel
theorem tests10 (j : Leaf) : overFrame (compact plan guide reply) ⟨true,true,plus⟩ j = true := by
  obtain ⟨r,b,d⟩ := j
  cases r <;> cases b <;> cases d
  · exact run10w1
  · exact run10w2
  · exact run10w3
  · exact run10w4
  · exact run10w5
  · exact run10w6
  · exact run10w7
  · exact run10w8
  · exact run10w9
  · exact run10w10
  · exact run10w11
  · exact run10w12
  · exact run10w13
  · exact run10w14
  · exact run10w15
  · exact run10w16
  · exact run10w17
  · exact run10w18
end Moments.Sharp.Table

end
