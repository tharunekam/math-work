'use strict';
// Relative to the central pin the set is {1,u,u^-1,v,v^-1,uv}.
// Exchanging the angle parameters fixes this set, exchanging its two arms.
const modelFourHost={
  H:[[1,0],[2,0],[-1,1],[0,1],[1,1],[2,1],[0,2],[1,2]],
  relative:[[0,1],[1,1],[0,-1]]
};
module.exports={modelFourHost};
