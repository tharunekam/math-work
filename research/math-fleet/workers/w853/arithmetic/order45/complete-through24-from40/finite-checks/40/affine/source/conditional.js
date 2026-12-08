'use strict';module.exports=(function conditional46(){
function generate(natural,verifyScale,stockJoint,dag,n,L,prefix,options={}){
 verifyScale(natural);
 const n0=natural.n,N=BigInt(n),Q=10n**12n,Z=1000000n,c=natural.scale.map(BigInt),P=Array(n).fill(0n),S=Array(n).fill(0n),width=Math.floor(Math.sqrt(L)),floor=(a,b)=>a/b-(a%b<0n?1n:0n),ceil=(a,b)=>-floor(-a,b);
 if(n0!==n||n!==45||L<=0||L%2)throw Error('order and energy');
 for(let d=1;d<n;d++)for(let i=0;i+d<n;i++){const w=c[i]*c[i+d];P[d]+=w;S[d]+=w*w;}
 const E=Array.from({length:n},()=>Array(n).fill(null));
 for(let i=1;i<n;i++)for(let j=Math.max(1,i-width);j<=Math.min(n-1,i+width);j++){
 const a=BigInt(j-i),aa=a<0n?-a:a,k=2n*Z*P[i],l=2n*Z*S[i]*a*a;
 E[i][j]=[floor(k*(Q*a-20n*aa),Q**3n),ceil(k*(Q*a+20n*aa),Q**3n),floor(l*(Q-20n)**2n,N*N*Q**6n),ceil(l*(Q+20n)**2n,N*N*Q**6n),2n*stockJoint.a[i]*a].map(Number);if(!E[i][j].every(Number.isSafeInteger))throw Error('edge inputs');}
 const D=16,q=dag(n,L,prefix);if(!q.count)throw Error('empty prefix');const lambdas=options.lambdas||[-8,0,4,8,12,14,16,18,20,24,32,48],etas=options.etas||[-1024,-512,-256,-192,-128,-96,-64,-48,-32,-24,-16,-12,-8,-4,0,4,8,12,16,24,32,48,64,96,128,192,256,512,1024,2048],costs=Array.from({length:n},()=>new Float64Array(n)),planes={raw:[],negRaw:[],joint:[]};
 for(const target of Object.keys(planes))for(const lam of target==='joint'?lambdas:[0])for(const eta of etas){for(let i=1;i<n;i++)for(let j=Math.max(1,i-width);j<=Math.min(n-1,i+width);j++){const [rl,rh,vl,vh,jl]=E[i][j];const p=D*(target==='joint'?jl:target==='raw'?rl:-rh)-lam*(lam>=0?rh:rl)-eta*(eta>=0?vh:vl);if(!Number.isSafeInteger(p))throw Error('integer direction');costs[i][j]=p;}const res=q.minCost(costs,0,true);planes[target].push([lam,eta,res.value]);}
 return {n,L,prefix,population:String(q.count),D,planes};
}
function endpoint(t,key,v0,v1,r0=0,r1=0){let best=-Infinity;for(const [a,b,q]of t.planes[key]){const x=q+t.L*(a*(a>=0?r0:r1)+b*(b>=0?v0:v1));if(!Number.isSafeInteger(x))throw Error('integer endpoint');const d=t.D*t.L,h=Math.floor(x/d);if(!Number.isSafeInteger(h)||BigInt(h)*BigInt(d)>BigInt(x)||BigInt(h+1)*BigInt(d)<=BigInt(x))throw Error('division');best=Math.max(best,h);}return best;}
return {generate,endpoint};
})();
