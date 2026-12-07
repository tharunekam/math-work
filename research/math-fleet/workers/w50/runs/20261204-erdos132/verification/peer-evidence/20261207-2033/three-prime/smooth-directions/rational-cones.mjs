export function openBox(cos,colours,ineq,D=6**8){
 const U=12*D,n=colours.length,abs=(v)=>v.reduce((s,x)=>s+Math.abs(x),0),dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0),gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
 function shrink(r){let g=r.reduce((z,y)=>gcd(z,y),0)||1;return r.map(y=>y/g);}
 function feasible(eq){
 let R=[...ineq.map(([v,b,strict=true])=>({v:[...v,U*b/6],strict})),...eq.flatMap(([w,b])=>[{v:[...w,b],strict:false},{v:[...w.map(x=>-x),-b],strict:false}])];
 for(let j=0;j<n;j++){const pos=R.filter(t=>t.v[0]>0),neg=R.filter(t=>t.v[0]<0),newRows=R.filter(t=>t.v[0]===0).map(t=>({v:t.v.slice(1),strict:t.strict}));
 for(const a of pos)for(const b of neg){const c=a.v.slice(1).map((v,i)=>v*(-b.v[0])+b.v[i+1]*a.v[0]);if(c.some(x=>!Number.isSafeInteger(x)))throw Error('linear feasibility integer range');newRows.push({v:shrink(c),strict:a.strict||b.strict});}
 const co=new Map;for(const r of newRows){if(!r.v.slice(0,-1).some(Boolean)&&!(r.strict?r.v.at(-1)>0:r.v.at(-1)>=0))return false;
 if(!r.v.slice(0,-1).some(Boolean))continue;let s=r.v.join(',');if(!co.has(s)||r.strict)co.set(s,r);}R=[...co.values()];}return true;}
 const cond=cos.cond.map(([w,b])=>[w,12*b+(U/4)*dot(w,colours)]);
 function branch(i,eq){if(i===cond.length)return feasible(eq);const [w,b]=cond[i];const lower=-abs(w)*U/6,upper=abs(w)*U/6;for(let k=Math.floor((lower-b)/U);k<=Math.ceil((upper-b)/U);k++){
 const v=b+k*U;if(v<lower||v>upper)continue;if(branch(i+1,[...eq,[w,v]]))return true;}return false;}
 return branch(0,[]);
}
