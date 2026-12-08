"use strict";
const {torusModel}=require("./load-torus-model.js");
const {characteristicGeometry}=require("./torus-characteristic-model.js");
const {registerConvolutionProfile}=require("./register-convolution-profile.js");
const {upperHull}=require("./replay-orientations.js");
function characteristicModelFrom(base,split,stage,crt,profiles){
 if(split.multiplier!==16384||split.groups.length!==238||stage.bounds.level!=="blocks180"||crt.census.primitive_cap!==6||crt.audit.primitive_cap!==6)throw Error("certificate pins");
 for(const g of split.groups){const key=g.support.join(",");if(!(key in base.data.R)||g.modes.some((m,i)=>m.mode!==[1,3][i]||m.lower!==split.multiplier*m.mode*g.support.reduce((a,b)=>a*b,1)))throw Error("split screen registration");}
 const residual=base.data.mode3ResidualFiberCaps["23,31"];for(const [j,t] of [0,1,1,0,1,1].entries())residual[j][3]=Math.min(residual[j][3],stage.bounds.phases[t].full);
 base.data.R["13,17,29"][0]=Math.min(base.data.R["13,17,29"][0],crt.census.primitive_cap);
 for(const z of profiles)registerConvolutionProfile(base.data,z,upperHull);
 base.data.characteristicGeometry=characteristicGeometry(split.groups);return base;
}
function characteristicModel(read){return characteristicModelFrom(torusModel(read),read("torus-split-16384.json"),read("composite-2139-stage-blocks180.json"),read("1119-joint-cap-6.json"),[138139,260339,339389,486949,683299,903211].map(p=>read("convolution-full-"+p+".json")));}
module.exports={characteristicModel,characteristicModelFrom};
