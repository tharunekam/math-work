import Traversal
import WindowDefs
import WitnessTable

namespace W115Phantom

def smallState0 : SearchState := rootState
def smallState2 : SearchState := [3,5].foldl childState smallState0
def smallState3 : SearchState := [7].foldl childState smallState2
def smallState4 : SearchState := [13].foldl childState smallState3
def smallState27 : SearchState := [19,31].foldl childState smallState3
def smallState53 : SearchState := [31].foldl childState smallState3
def smallState102 : SearchState := [3,7].foldl childState smallState0
def smallState104 : SearchState := [11,13].foldl childState smallState102
def smallState134 : SearchState := [13].foldl childState smallState102

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem smallPass27 : traverse smallWindow Phantom65537.h2DivisorCandidates [] 2 smallState27 = true := by
  decide +kernel

theorem smallImpossible27 {I} (m : Model smallWindow I) : ¬ StateHolds I smallState27 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ smallPass27

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem smallPass53 : traverse smallWindow Phantom65537.h2DivisorCandidates [] 4 smallState53 = true := by
  decide +kernel

theorem smallImpossible53 {I} (m : Model smallWindow I) : ¬ StateHolds I smallState53 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ smallPass53

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem smallPass4 : traverse smallWindow Phantom65537.h2DivisorCandidates [] 3 smallState4 = true := by
  decide +kernel

theorem smallImpossible4 {I} (m : Model smallWindow I) : ¬ StateHolds I smallState4 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ smallPass4

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem smallPass3 : traverse smallWindow Phantom65537.h2DivisorCandidates [smallState4,smallState27,smallState53] 4 smallState3 = true := by
  decide +kernel

theorem smallImpossible3 {I} (m : Model smallWindow I) : ¬ StateHolds I smallState3 :=
  traverse_sound m Phantom65537.h2DivisorCandidates (frontier_cons (smallImpossible4 m) (frontier_cons (smallImpossible27 m) (frontier_cons (smallImpossible53 m) frontier_nil))) _ _ smallPass3

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem smallPass104 : traverse smallWindow Phantom65537.h2DivisorCandidates [] 4 smallState104 = true := by
  decide +kernel

theorem smallImpossible104 {I} (m : Model smallWindow I) : ¬ StateHolds I smallState104 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ smallPass104

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem smallPass134 : traverse smallWindow Phantom65537.h2DivisorCandidates [] 4 smallState134 = true := by
  decide +kernel

theorem smallImpossible134 {I} (m : Model smallWindow I) : ¬ StateHolds I smallState134 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ smallPass134

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem smallPass102 : traverse smallWindow Phantom65537.h2DivisorCandidates [smallState104,smallState134] 5 smallState102 = true := by
  decide +kernel

theorem smallImpossible102 {I} (m : Model smallWindow I) : ¬ StateHolds I smallState102 :=
  traverse_sound m Phantom65537.h2DivisorCandidates (frontier_cons (smallImpossible104 m) (frontier_cons (smallImpossible134 m) frontier_nil)) _ _ smallPass102

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem smallPass2 : traverse smallWindow Phantom65537.h2DivisorCandidates [smallState3] 6 smallState2 = true := by
  decide +kernel

theorem smallImpossible2 {I} (m : Model smallWindow I) : ¬ StateHolds I smallState2 :=
  traverse_sound m Phantom65537.h2DivisorCandidates (frontier_cons (smallImpossible3 m) frontier_nil) _ _ smallPass2

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem smallPass0 : traverse smallWindow Phantom65537.h2DivisorCandidates [smallState2,smallState102] 6 smallState0 = true := by
  decide +kernel

theorem smallImpossible0 {I} (m : Model smallWindow I) : ¬ StateHolds I smallState0 :=
  traverse_sound m Phantom65537.h2DivisorCandidates (frontier_cons (smallImpossible2 m) (frontier_cons (smallImpossible102 m) frontier_nil)) _ _ smallPass0

end W115Phantom
#print axioms W115Phantom.smallImpossible0
