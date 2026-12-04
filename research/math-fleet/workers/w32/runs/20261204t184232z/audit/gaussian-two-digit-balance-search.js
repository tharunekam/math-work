// Exact coefficient comparisons, suitable for Node.js.
const answers=(()=>{
// Exact two-digit balancing test. A: nonzero mod-M Gaussian points of norm divisible by M in a centered coordinate square; B: points of MZ[i] in the same square. P=A−B. For θ²=tθ+s, θ real irrational, labels of N(p−θq) are integer pairs (Np+sNq,tNq−2dot).
function experiment(M,R,models){const A=[], B=[];for(let x=-R;x<=R;x++)for(let y=-R;y<=R;y++){let n=x*x+y*y;if(x%M===0&&y%M===0)B.push([x,y]);else if(n%M===0)A.push([x,y]);}let SD=new Set;const st=4*R+1;for(const a of A)for(const b of B) SD.add((a[0]-b[0]+2*R)*st+a[1]-b[1]+2*R);const P=[...SD].map(j=>{let x=Math.floor(j/st)-2*R,y=j%st-2*R;return [x,y,x*x+y*y]});let mx=Math.max(...P.map(a=>a[2]));let counts=[];for(const [s,t] of models){let labels=new Set;const rad=2*(Math.abs(t)+2)*mx+1,offset=(Math.abs(t)+2)*mx;for(const [x,y,n] of P)for(const [u,v,m] of P){const A0=n+s*m,A1=t*m-2*(x*u+y*v);labels.add(A0*rad+A1+offset);}counts.push({s,t,distances:labels.size,ratio:labels.size/(A.length*B.length)});}
return {modulus:M,halfSide:R,a:A.length,b:B.length,balanced:A.length*B.length,vectorDifferences:P.length,baseNorms:new Set(P.map(x=>x[2])).size,models:counts};}
const out=[];for(const [m,r] of [[5,5],[5,8],[5,12],[13,13]]){const models=[[2,0],[3,0],[5,0],[1,1],[1,2],[-1,3],[6,0],[10,0],[2,2]];out.push(experiment(m,r,models));}return out;
})();
console.log(JSON.stringify(answers,null,2));
