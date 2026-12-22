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

theorem old0 : Moments.Sharp.next plan ⟨false,false,gap⟩ = true := by decide +kernel
theorem run0w1 : overFrame (compact plan guide reply) ⟨false,false,gap⟩ ⟨false,gap,gap⟩ = true := by decide +kernel
theorem run0w2 : overFrame (compact plan guide reply) ⟨false,false,gap⟩ ⟨false,gap,plus⟩ = true := by decide +kernel
theorem run0w3 : overFrame (compact plan guide reply) ⟨false,false,gap⟩ ⟨false,gap,minus⟩ = true := by decide +kernel
theorem run0w4 : overFrame (compact plan guide reply) ⟨false,false,gap⟩ ⟨false,plus,gap⟩ = true := by decide +kernel
theorem run0w5 : overFrame (compact plan guide reply) ⟨false,false,gap⟩ ⟨false,plus,plus⟩ = true := by decide +kernel
theorem run0w6 : overFrame (compact plan guide reply) ⟨false,false,gap⟩ ⟨false,plus,minus⟩ = true := by decide +kernel
theorem run0w7 : overFrame (compact plan guide reply) ⟨false,false,gap⟩ ⟨false,minus,gap⟩ = true := by decide +kernel
theorem run0w8 : overFrame (compact plan guide reply) ⟨false,false,gap⟩ ⟨false,minus,plus⟩ = true := by decide +kernel
theorem run0w9 : overFrame (compact plan guide reply) ⟨false,false,gap⟩ ⟨false,minus,minus⟩ = true := by decide +kernel
theorem run0w10 : overFrame (compact plan guide reply) ⟨false,false,gap⟩ ⟨true,gap,gap⟩ = true := by decide +kernel
theorem run0w11 : overFrame (compact plan guide reply) ⟨false,false,gap⟩ ⟨true,gap,plus⟩ = true := by decide +kernel
theorem run0w12 : overFrame (compact plan guide reply) ⟨false,false,gap⟩ ⟨true,gap,minus⟩ = true := by decide +kernel
theorem run0w13 : overFrame (compact plan guide reply) ⟨false,false,gap⟩ ⟨true,plus,gap⟩ = true := by decide +kernel
theorem run0w14 : overFrame (compact plan guide reply) ⟨false,false,gap⟩ ⟨true,plus,plus⟩ = true := by decide +kernel
theorem run0w15 : overFrame (compact plan guide reply) ⟨false,false,gap⟩ ⟨true,plus,minus⟩ = true := by decide +kernel
theorem run0w16 : overFrame (compact plan guide reply) ⟨false,false,gap⟩ ⟨true,minus,gap⟩ = true := by decide +kernel
theorem run0w17 : overFrame (compact plan guide reply) ⟨false,false,gap⟩ ⟨true,minus,plus⟩ = true := by decide +kernel
theorem run0w18 : overFrame (compact plan guide reply) ⟨false,false,gap⟩ ⟨true,minus,minus⟩ = true := by decide +kernel
theorem tests0 (j : Leaf) : overFrame (compact plan guide reply) ⟨false,false,gap⟩ j = true := by
  obtain ⟨r,b,d⟩ := j
  cases r <;> cases b <;> cases d
  · exact run0w1
  · exact run0w2
  · exact run0w3
  · exact run0w4
  · exact run0w5
  · exact run0w6
  · exact run0w7
  · exact run0w8
  · exact run0w9
  · exact run0w10
  · exact run0w11
  · exact run0w12
  · exact run0w13
  · exact run0w14
  · exact run0w15
  · exact run0w16
  · exact run0w17
  · exact run0w18
end Moments.Sharp.Table

namespace Moments.Sharp.Table
open Arc Fifth
set_option maxHeartbeats 14000000
set_option maxRecDepth 16000

theorem old3 : Moments.Sharp.next plan ⟨false,true,gap⟩ = true := by decide +kernel
theorem run3w1 : overFrame (compact plan guide reply) ⟨false,true,gap⟩ ⟨false,gap,gap⟩ = true := by decide +kernel
theorem run3w2 : overFrame (compact plan guide reply) ⟨false,true,gap⟩ ⟨false,gap,plus⟩ = true := by decide +kernel
theorem run3w3 : overFrame (compact plan guide reply) ⟨false,true,gap⟩ ⟨false,gap,minus⟩ = true := by decide +kernel
theorem run3w4 : overFrame (compact plan guide reply) ⟨false,true,gap⟩ ⟨false,plus,gap⟩ = true := by decide +kernel
theorem run3w5 : overFrame (compact plan guide reply) ⟨false,true,gap⟩ ⟨false,plus,plus⟩ = true := by decide +kernel
theorem run3w6 : overFrame (compact plan guide reply) ⟨false,true,gap⟩ ⟨false,plus,minus⟩ = true := by decide +kernel
theorem run3w7 : overFrame (compact plan guide reply) ⟨false,true,gap⟩ ⟨false,minus,gap⟩ = true := by decide +kernel
theorem run3w8 : overFrame (compact plan guide reply) ⟨false,true,gap⟩ ⟨false,minus,plus⟩ = true := by decide +kernel
theorem run3w9 : overFrame (compact plan guide reply) ⟨false,true,gap⟩ ⟨false,minus,minus⟩ = true := by decide +kernel
theorem run3w10 : overFrame (compact plan guide reply) ⟨false,true,gap⟩ ⟨true,gap,gap⟩ = true := by decide +kernel
theorem run3w11 : overFrame (compact plan guide reply) ⟨false,true,gap⟩ ⟨true,gap,plus⟩ = true := by decide +kernel
theorem run3w12 : overFrame (compact plan guide reply) ⟨false,true,gap⟩ ⟨true,gap,minus⟩ = true := by decide +kernel
theorem run3w13 : overFrame (compact plan guide reply) ⟨false,true,gap⟩ ⟨true,plus,gap⟩ = true := by decide +kernel
theorem run3w14 : overFrame (compact plan guide reply) ⟨false,true,gap⟩ ⟨true,plus,plus⟩ = true := by decide +kernel
theorem run3w15 : overFrame (compact plan guide reply) ⟨false,true,gap⟩ ⟨true,plus,minus⟩ = true := by decide +kernel
theorem run3w16 : overFrame (compact plan guide reply) ⟨false,true,gap⟩ ⟨true,minus,gap⟩ = true := by decide +kernel
theorem run3w17 : overFrame (compact plan guide reply) ⟨false,true,gap⟩ ⟨true,minus,plus⟩ = true := by decide +kernel
theorem run3w18 : overFrame (compact plan guide reply) ⟨false,true,gap⟩ ⟨true,minus,minus⟩ = true := by decide +kernel
theorem tests3 (j : Leaf) : overFrame (compact plan guide reply) ⟨false,true,gap⟩ j = true := by
  obtain ⟨r,b,d⟩ := j
  cases r <;> cases b <;> cases d
  · exact run3w1
  · exact run3w2
  · exact run3w3
  · exact run3w4
  · exact run3w5
  · exact run3w6
  · exact run3w7
  · exact run3w8
  · exact run3w9
  · exact run3w10
  · exact run3w11
  · exact run3w12
  · exact run3w13
  · exact run3w14
  · exact run3w15
  · exact run3w16
  · exact run3w17
  · exact run3w18
end Moments.Sharp.Table

namespace Moments.Sharp.Table
open Arc Fifth
set_option maxHeartbeats 14000000
set_option maxRecDepth 16000

theorem old6 : Moments.Sharp.next plan ⟨true,false,gap⟩ = true := by decide +kernel
theorem run6w1 : overFrame (compact plan guide reply) ⟨true,false,gap⟩ ⟨false,gap,gap⟩ = true := by decide +kernel
theorem run6w2 : overFrame (compact plan guide reply) ⟨true,false,gap⟩ ⟨false,gap,plus⟩ = true := by decide +kernel
theorem run6w3 : overFrame (compact plan guide reply) ⟨true,false,gap⟩ ⟨false,gap,minus⟩ = true := by decide +kernel
theorem run6w4 : overFrame (compact plan guide reply) ⟨true,false,gap⟩ ⟨false,plus,gap⟩ = true := by decide +kernel
theorem run6w5 : overFrame (compact plan guide reply) ⟨true,false,gap⟩ ⟨false,plus,plus⟩ = true := by decide +kernel
theorem run6w6 : overFrame (compact plan guide reply) ⟨true,false,gap⟩ ⟨false,plus,minus⟩ = true := by decide +kernel
theorem run6w7 : overFrame (compact plan guide reply) ⟨true,false,gap⟩ ⟨false,minus,gap⟩ = true := by decide +kernel
theorem run6w8 : overFrame (compact plan guide reply) ⟨true,false,gap⟩ ⟨false,minus,plus⟩ = true := by decide +kernel
theorem run6w9 : overFrame (compact plan guide reply) ⟨true,false,gap⟩ ⟨false,minus,minus⟩ = true := by decide +kernel
theorem run6w10 : overFrame (compact plan guide reply) ⟨true,false,gap⟩ ⟨true,gap,gap⟩ = true := by decide +kernel
theorem run6w11 : overFrame (compact plan guide reply) ⟨true,false,gap⟩ ⟨true,gap,plus⟩ = true := by decide +kernel
theorem run6w12 : overFrame (compact plan guide reply) ⟨true,false,gap⟩ ⟨true,gap,minus⟩ = true := by decide +kernel
theorem run6w13 : overFrame (compact plan guide reply) ⟨true,false,gap⟩ ⟨true,plus,gap⟩ = true := by decide +kernel
theorem run6w14 : overFrame (compact plan guide reply) ⟨true,false,gap⟩ ⟨true,plus,plus⟩ = true := by decide +kernel
theorem run6w15 : overFrame (compact plan guide reply) ⟨true,false,gap⟩ ⟨true,plus,minus⟩ = true := by decide +kernel
theorem run6w16 : overFrame (compact plan guide reply) ⟨true,false,gap⟩ ⟨true,minus,gap⟩ = true := by decide +kernel
theorem run6w17 : overFrame (compact plan guide reply) ⟨true,false,gap⟩ ⟨true,minus,plus⟩ = true := by decide +kernel
theorem run6w18 : overFrame (compact plan guide reply) ⟨true,false,gap⟩ ⟨true,minus,minus⟩ = true := by decide +kernel
theorem tests6 (j : Leaf) : overFrame (compact plan guide reply) ⟨true,false,gap⟩ j = true := by
  obtain ⟨r,b,d⟩ := j
  cases r <;> cases b <;> cases d
  · exact run6w1
  · exact run6w2
  · exact run6w3
  · exact run6w4
  · exact run6w5
  · exact run6w6
  · exact run6w7
  · exact run6w8
  · exact run6w9
  · exact run6w10
  · exact run6w11
  · exact run6w12
  · exact run6w13
  · exact run6w14
  · exact run6w15
  · exact run6w16
  · exact run6w17
  · exact run6w18
end Moments.Sharp.Table

namespace Moments.Sharp.Table
open Arc Fifth
set_option maxHeartbeats 14000000
set_option maxRecDepth 16000

theorem old9 : Moments.Sharp.next plan ⟨true,true,gap⟩ = true := by decide +kernel
theorem run9w1 : overFrame (compact plan guide reply) ⟨true,true,gap⟩ ⟨false,gap,gap⟩ = true := by decide +kernel
theorem run9w2 : overFrame (compact plan guide reply) ⟨true,true,gap⟩ ⟨false,gap,plus⟩ = true := by decide +kernel
theorem run9w3 : overFrame (compact plan guide reply) ⟨true,true,gap⟩ ⟨false,gap,minus⟩ = true := by decide +kernel
theorem run9w4 : overFrame (compact plan guide reply) ⟨true,true,gap⟩ ⟨false,plus,gap⟩ = true := by decide +kernel
theorem run9w5 : overFrame (compact plan guide reply) ⟨true,true,gap⟩ ⟨false,plus,plus⟩ = true := by decide +kernel
theorem run9w6 : overFrame (compact plan guide reply) ⟨true,true,gap⟩ ⟨false,plus,minus⟩ = true := by decide +kernel
theorem run9w7 : overFrame (compact plan guide reply) ⟨true,true,gap⟩ ⟨false,minus,gap⟩ = true := by decide +kernel
theorem run9w8 : overFrame (compact plan guide reply) ⟨true,true,gap⟩ ⟨false,minus,plus⟩ = true := by decide +kernel
theorem run9w9 : overFrame (compact plan guide reply) ⟨true,true,gap⟩ ⟨false,minus,minus⟩ = true := by decide +kernel
theorem run9w10 : overFrame (compact plan guide reply) ⟨true,true,gap⟩ ⟨true,gap,gap⟩ = true := by decide +kernel
theorem run9w11 : overFrame (compact plan guide reply) ⟨true,true,gap⟩ ⟨true,gap,plus⟩ = true := by decide +kernel
theorem run9w12 : overFrame (compact plan guide reply) ⟨true,true,gap⟩ ⟨true,gap,minus⟩ = true := by decide +kernel
theorem run9w13 : overFrame (compact plan guide reply) ⟨true,true,gap⟩ ⟨true,plus,gap⟩ = true := by decide +kernel
theorem run9w14 : overFrame (compact plan guide reply) ⟨true,true,gap⟩ ⟨true,plus,plus⟩ = true := by decide +kernel
theorem run9w15 : overFrame (compact plan guide reply) ⟨true,true,gap⟩ ⟨true,plus,minus⟩ = true := by decide +kernel
theorem run9w16 : overFrame (compact plan guide reply) ⟨true,true,gap⟩ ⟨true,minus,gap⟩ = true := by decide +kernel
theorem run9w17 : overFrame (compact plan guide reply) ⟨true,true,gap⟩ ⟨true,minus,plus⟩ = true := by decide +kernel
theorem run9w18 : overFrame (compact plan guide reply) ⟨true,true,gap⟩ ⟨true,minus,minus⟩ = true := by decide +kernel
theorem tests9 (j : Leaf) : overFrame (compact plan guide reply) ⟨true,true,gap⟩ j = true := by
  obtain ⟨r,b,d⟩ := j
  cases r <;> cases b <;> cases d
  · exact run9w1
  · exact run9w2
  · exact run9w3
  · exact run9w4
  · exact run9w5
  · exact run9w6
  · exact run9w7
  · exact run9w8
  · exact run9w9
  · exact run9w10
  · exact run9w11
  · exact run9w12
  · exact run9w13
  · exact run9w14
  · exact run9w15
  · exact run9w16
  · exact run9w17
  · exact run9w18
end Moments.Sharp.Table

end
