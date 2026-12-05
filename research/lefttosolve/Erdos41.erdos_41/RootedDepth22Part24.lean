module
prelude
public import RootedDepth22Base

@[expose] public section

namespace Erdos41.RootedDepth22Lower

set_option maxRecDepth 32768
set_option maxHeartbeats 800000000
set_option exponentiation.threshold 32768
set_option Elab.async false

private theorem part_3926 : FrontierCandidates.empty deadline 7 15 (3926::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3926::reversedPrefix) [4335,4382,4501,4558,4675,4790]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3927 : FrontierCandidates.empty deadline 7 15 (3927::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3927::reversedPrefix) [4336,4383,4502,4559,4676,4791]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3932 : FrontierCandidates.empty deadline 7 15 (3932::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3932::reversedPrefix) [4341,4388,4507,4564,4681,4796]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3934 : FrontierCandidates.empty deadline 7 15 (3934::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3934::reversedPrefix) [4343,4509,4566,4683,4798]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3960 : FrontierCandidates.empty deadline 7 15 (3960::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3960::reversedPrefix) [4369,4416,4535,4592,4709,4824]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3966 : FrontierCandidates.empty deadline 7 15 (3966::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3966::reversedPrefix) [4375,4422,4541,4598,4715,4830]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3967 : FrontierCandidates.empty deadline 7 15 (3967::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3967::reversedPrefix) [4376,4423,4542,4599,4716,4831]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

def keys24 : List Nat := [3926,3927,3931,3932,3933,3934,3935,3936,3937,3938,3939,3940,3941,3942,3943,3944,3945,3946,3947,3948,3949,3950,3952,3954,3955,3956,3957,3958,3959,3960,3961,3962,3963,3964,3965,3966,3967,3968,3969,3970,3971,3972,3974,3976,3977,3978,3979,3980,3981,3982,3983,3984,3985,3986,3988,3989,3990,3991,3992,3993,3995,3997,3999,4000,4001,4002,4004,4006,4007,4011,4014,4015,4016,4017,4019,4020,4021,4022,4023,4024,4025,4027,4028,4029,4031,4037,4038,4040,4041,4042,4043,4044,4045]

theorem holds24 : keys24.all childDies=true := by
  apply List.all_eq_true.mpr
  intro x hx
  simp only [keys24,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_3926
  next => exact part_3927
  next => decide +kernel
  next => exact part_3932
  next => decide +kernel
  next => exact part_3934
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => exact part_3960
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => exact part_3966
  next => exact part_3967
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel

end Erdos41.RootedDepth22Lower
#print axioms Erdos41.RootedDepth22Lower.holds24
