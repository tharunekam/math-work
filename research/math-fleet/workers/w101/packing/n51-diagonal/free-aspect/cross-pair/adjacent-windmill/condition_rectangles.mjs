/** Compile only dimensions which can occur on either composite arm of the
 * three-oblong square windmill, along with the three compulsory labels.
 * Rule applications preserve rectangle dimensions. Therefore shape filtering
 * may precede the complete descendant search even for a large temporary tile.
 */
export function indexWindmillShapes(cap) {
 const groups=new Map(),bit=k=>1n<<BigInt(k-1);
 function add(a,b,f){const key=Math.min(a,b)+"/"+Math.max(a,b);if(!groups.has(key))groups.set(key,new Set());groups.get(key).add(f);}
 for(let k=1;k<=cap;k++)for(const [g,q] of [[k,k+1],[k+1,k]])
 for(let l=1;l<=cap;l++)if(l!==k)for(const [span,b] of [[l,l+1],[l+1,l]]){
   const r=span-g;if(r<1)continue;
   for(const sign of [-1,1]){const c=b+q+sign,j=Math.min(c,b+q),side=c+span,t=side-b-q;
     if(t<1||side%2||j<1||j>cap||j===k||j===l)continue;
     const f=bit(k)|bit(j)|bit(l);add(r,t+q,f);add(c+g,t,f);
   }
 }
 return new Map([...groups].map(([s,v])=>[s,[...v]]));
}

export function windmillSourceSlice(sourceRows,sourceKind,cap,shapes,bounds,expand) {
 const groups=new Map(),allowed=(1n<<BigInt(cap))-1n,kept=new Map();
 for(const row of sourceRows){
   const [u,v,h]=row,key=u+"/"+v,m=BigInt("0x"+h);
   if(!shapes.has(key)||m&~bounds.eligible||!bounds.possible(m))continue;
   const compact=sourceKind<0?row:[u,v,h,sourceKind,...row.slice(3)];
   if(!groups.has(key))groups.set(key,new Map());groups.get(key).set(h,compact);
 }
 for(const [key,dict] of groups){
   const fixed=shapes.get(key),family=expand([...dict.keys()].map(h=>BigInt("0x"+h)),allowed,bounds.eligible,bounds.possible);
   for(const m of family.positive){
     if(!fixed.some(f=>!(f&m)))continue;
     const r=family.recipe(m),s=dict.get(r.root);
     kept.set(key+"/"+r.mask,[s[0],s[1],r.mask,s.slice(2),r.replacements]);
   }
 }
 return [...kept.values()];
}
