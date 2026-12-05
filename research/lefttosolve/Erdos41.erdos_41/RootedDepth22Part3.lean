module
prelude
public import RootedDepth22Base

@[expose] public section

namespace Erdos41.RootedDepth22Lower

set_option maxRecDepth 32768
set_option maxHeartbeats 800000000
set_option exponentiation.threshold 32768
set_option Elab.async false

private theorem part_3058_3633 : FrontierCandidates.empty deadline 6 16 (3633::3058::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3633::3058::reversedPrefix) [5038,5053,5190,5246,5276,5289,5328,5386,5403,5452,5455,5478,5484,5496,5507,5512,5523,5539,5551,5628,5638,5665,5742,5747,5750,5762,5765,5776,5781,5789,5792,5799,5818,5827,5831,5836,5851,5862,5872,5903,5915]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3058_3922 : FrontierCandidates.empty deadline 6 16 (3922::3058::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3922::3058::reversedPrefix) [5039,5273,5277,5285,5299,5342,5370,5494,5523,5552,5559,5602,5619,5633,5675,5718,5741,5775,5785,5801,5814,5871,5896,5903,5918,5927]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3058_4169 : FrontierCandidates.empty deadline 6 16 (4169::3058::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (4169::3058::reversedPrefix) [5307,5370,5411,5481,5515,5546,5594,5603,5628,5667,5676,5784,5798,5799,5863,5872,5900,5922]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3058_4175 : FrontierCandidates.empty deadline 6 16 (4175::3058::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (4175::3058::reversedPrefix) [5039,5328,5340,5507,5512,5535,5552,5580,5628,5634,5673,5682,5732,5747,5776,5818,5831,5872,5900,5901,5928]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3058_4300 : FrontierCandidates.empty deadline 6 16 (4300::3058::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (4300::3058::reversedPrefix) [4756,4932,5411,5415,5438,5453,5612,5632,5660,5677,5705,5707,5725,5753,5756,5798,5872,5901,5915,5927,5929,5930]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3058 : FrontierCandidates.empty deadline 7 15 (3058::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3058::reversedPrefix) [3633,3922,4167,4169,4173,4175,4196,4211,4223,4237,4259,4300,4370,4395,4404,4409,4413,4418,4435,4463,4465,4474,4478,4483,4492,4506,4511,4514,4517,4556,4565,4630,4673,4683,4685,4687,4688,4695,4701,4714,4728,4729,4732,4738,4752,4753,4755,4756,4761,4763,4766,4769,4783,4784,4789,4791,4811,4828,4838,4854,4868,4873,4877,4880,4881,4895,4903,4904,4909,4911,4921,4925,4928,4929,4932,4937,4940,4947]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => exact part_3058_3633
    next => exact part_3058_3922
    next => decide +kernel
    next => exact part_3058_4169
    next => decide +kernel
    next => exact part_3058_4175
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => exact part_3058_4300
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

private theorem part_3112_3976 : FrontierCandidates.empty deadline 6 16 (3976::3112::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3976::3112::reversedPrefix) [5308,5327,5331,5336,5345,5353,5468,5594,5603,5632,5673,5687,5699,5719,5720,5740,5756,5820,5839,5855,5862,5882,5894,5932]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3112 : FrontierCandidates.empty deadline 7 15 (3112::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3112::reversedPrefix) [3976,4221,4223,4227,4229,4250,4294,4354,4444,4463,4467,4472,4475,4480,4481,4517,4519,4522,4528,4537,4604,4610,4619,4669,4713,4725,4727,4730,4739,4742,4749,4755,4768,4773,4782,4786,4792,4806,4807,4808,4809,4810,4815,4817,4820,4823,4835,4837,4838,4843,4853,4855,4856,4859,4865,4867,4873,4876,4892,4908,4922,4934,4938]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => exact part_3112_3976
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
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel

def keys3 : List Nat := [3058,3112]

theorem holds3 : keys3.all childDies=true := by
  apply List.all_eq_true.mpr
  intro x hx
  simp only [keys3,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  next => exact part_3058
  next => exact part_3112

end Erdos41.RootedDepth22Lower
#print axioms Erdos41.RootedDepth22Lower.holds3
