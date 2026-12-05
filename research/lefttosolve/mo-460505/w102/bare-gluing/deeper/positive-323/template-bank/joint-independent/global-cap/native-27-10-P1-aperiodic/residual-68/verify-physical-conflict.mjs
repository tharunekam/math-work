export function replayPhysicalConflict(g,flags,witness){
 const {N,D}=g,start=witness.fragment*N,state=flags.slice(start,start+N),pows=[1,3,9,27,81,243,729];
 const add=(a,b)=>pows.reduce((s,k)=>s+k*((Math.floor(a/k)%3+Math.floor(b/k)%3)%3),0),neg=a=>add(a,a),sub=(a,b)=>add(a,neg(b)),rep=a=>Math.min(a,neg(a));
 const points=[];for(let p=0;p<N;p++)if(state[p]===1)points.push(p);const basis=[],piv=Array(7).fill(null);
 for(const x of points.slice(1)){const d=sub(x,points[0]),v=pows.map(k=>Math.floor(d/k)%3);
  for(let i=0;i<7;i++){if(!v[i])continue;if(piv[i]){const b=v[i];for(let j=i;j<7;j++)v[j]=(v[j]+6-b*piv[i][j])%3;}else{piv[i]=v.map(q=>q*v[i]%3);basis.push(x);break;}}if(basis.length===4)break;
 }
 if(basis.length!==4)throw Error('unsigned vector/nonvector distinction not justified');
 function check(x,value,reason){
  if(reason[0]==='native line'){const [,a,b]=reason;return state[a]===1&&state[b]===value&&new Set([a,b,x]).size===3&&D[sub(a,b)]===add(add(a,b),x);}
  if(reason[0]==='full plane'){let total=0;for(const v of state)if(v===1)total++;return total===27&&value===2&&state[x]!==1;}
  const [kind,s,id,a,b]=reason,h=g.hosts.find(k=>k.support===s&&k.id===id);if(!h||a===b||state[a]!==1||state[b]!==1||!h.space.includes(rep(sub(a,b))))return false;
  const t=D[sub(a,b)],third=sub(t,add(a,b));if(t<0)return false;
  if(kind==='intersection third')return x===third&&value===1;
  return kind==='exact vector intersection'&&value===2&&x!==a&&x!==b&&x!==third&&h.space.includes(rep(sub(a,x)));
 }
 for(const [x,v,reason]of witness.steps){if(state[x]||!check(x,v,reason))throw Error('invalid physical intermediate');state[x]=v;}
 if(witness.kind==='28 points'){
  if(new Set(witness.points).size!==28||!witness.points.every(x=>state[x]===1))throw Error('invalid point bound');
 }else if(witness.observed===witness.deduced||!state[witness.point]||state[witness.point]!==witness.observed||!check(witness.point,witness.deduced,witness.why))throw Error('invalid physical terminal');
 return {fragment:witness.fragment,rank_four:[points[0],...basis],steps:witness.steps.length};
}