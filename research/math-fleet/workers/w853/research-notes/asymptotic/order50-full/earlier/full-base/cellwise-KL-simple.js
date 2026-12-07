"use strict";
// Tighten the KL estimate for the already chosen, feasible integer row repair.
// Every supporting-plane slope is identical to the original slope.
function improve(original){
 const old='loss=add(loss,[J.reduce((s,j)=>s+e[j]**2n,0n),Z*L]);';
 const replacement=`const baseLoss=[J.reduce((s,j)=>s+e[j]**2n,0n),Z*L],scaleKL=10n**20n;
  const lowerCells=F.map((u,i)=>u[g]*J.reduce((v,j)=>v<M[i][j]?v:M[i][j],M[i][J[0]]));
  let rounded=0n;
  for(let i=0;i<n;i++)if(lowerCells[i])for(const j of J){
   const mass=F[i][g]*M[i][j], c=lowerCells[i]*e[j], B=L*mass;
   if(!mass||!c)continue;if(c< -B)throw Error("negative repaired probability");
   let den=B;if(c>=0n)den=2n*B;else if(2n*(B+c)>den)den=2n*(B+c);
   const bot=Z*L*den;rounded+=(scaleKL*c*c+bot-1n)/bot;
  }
  const better=rounded*baseLoss[1]<=scaleKL*baseLoss[0]?[rounded,scaleKL]:baseLoss;
  loss=add(loss,better);`;
 if(original.split(old).length!==2)throw Error('KL repair source mismatch');return original.replace(old,replacement);
}
module.exports={improve};