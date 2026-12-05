// Marked ambient vector-host enumeration and original-coordinate certification.
// All signed antecedents are explicit parameters. A fixed plane may occur twice
// when the conditional input specifies just one primary host.
export function enumerateMandatoryHost(g,{primary,secondary,native,flags,negativeMask,templateBank,additional,axis,total,descending=true}){
 const {N,F,rep,opp,add,sub}=g,d=axis,s=total;
 const T=Int16Array.from(native),hostMaps=[new Map(primary),new Map(secondary)];
 for(const [a,t]of [...primary,...secondary,...additional,[d,s]])for(const z of [a,rep[add(a,t)],rep[sub(a,t)]]){if(T[z]>=0&&T[z]!==t)throw Error('inconsistent given signed defects');T[z]=T[opp[z]]=t;}
 const X=[],pairs=Array.from({length:N},()=>[]),planes=[],short=[];
 for(let f=0;f<F;f++){const pts=[];for(let x=0;x<N;x++)if(flags[f*N+x]===1)pts.push(x);X.push(pts);for(let i=1;i<pts.length;i++)for(let j=0;j<i;j++)pairs[rep[sub(pts[i],pts[j])]].push([f,pts[i],pts[j]]);}
 for(let a=1;a<N;a++)if(rep[a]===a&&T[a]>=0){const t=T[a];if(t)planes.push([a,rep[t],rep[add(a,t)],rep[sub(a,t)]]);else short.push(a);}
 const local=Array.from({length:26},(_,i)=>i+1).filter(a=>a===rep[a]),bankrows=[];for(let i=0;i<3744;i++)if(templateBank[13*i]===3)bankrows.push(i);if(bankrows.length!==108)throw Error('wrong local templates');
 const span=w=>[0,w,opp[w]].flatMap(v=>[0,s,opp[s]].flatMap(y=>[0,d,opp[d]].map(x=>add(x,add(y,v)))));
 const seen=new Set(span(0)),rules=[],ruleIDs=new Map(),good=[],grades=[];
 function rule(name,...args){const rec=[name,...args],key=JSON.stringify(rec);if(!ruleIDs.has(key)){ruleIDs.set(key,rules.length);rules.push(rec);}return ruleIDs.get(key);}
 for(let v=1;v<N;v++){const w=descending?N-v:v;if(seen.has(w))continue;const points=span(w),axes=local.map(j=>rep[points[j]]),on=new Set(points),A=new Set(axes);for(const x of points)seen.add(x);let bad=-1;
 for(let i=0;i<hostMaps.length;i++){const H=hostMaps[i],c=axes.filter(x=>H.has(x));if(c.length>1&&c.length<13){bad=rule('distinct_hosts',i,c[0],c[1],axes.find(x=>!H.has(x)));break;}}
 if(bad<0)for(const L of planes){const hit=L.find(x=>A.has(x)),miss=L.find(x=>!A.has(x));if(hit!==undefined&&miss!==undefined){bad=rule('known_nonshort_space',L[0],T[L[0]],hit,miss);break;}}
 const req=new Map();if(bad<0)for(let f=0;f<F;f++){const buckets=[];for(const x of X[f]){let group=buckets.find(B=>on.has(sub(x,B[0])));if(!group)buckets.push(group=[]);group.push(x);}
 for(const B of buckets){if(B.length>3){bad=rule('four_positive_coset',f,...B.slice(0,4));break;}if(B.length!==3)continue;const [x,y,z]=B,t=add(x,add(y,z));
 for(const a of [rep[sub(x,y)],rep[sub(y,z)],rep[sub(z,x)]]){if(req.has(a)&&req.get(a)[0]!==t){bad=rule('two_mandatory_coset_triples',a,...req.get(a),t,f,x,y,z);break;}req.set(a,[t,f,x,y,z]);}if(bad>=0)break;}if(bad>=0)break;}
 if(bad>=0){grades.push([w,bad]);continue;}
 const memo=new Map();function why(a,t){const k=a*N+t;if(memo.has(k))return memo.get(k);let res=-1;
 if(T[a]>=0&&T[a]!==t)res=rule('known_value',a,t,T[a]);else if(req.has(a)&&req.get(a)[0]!==t)res=rule('mandatory_coset_value',a,t,...req.get(a));else if((negativeMask[k>>3]>>(k&7))&1)res=rule('certified_forbidden_cell',a,t);
 else for(const[f,x,y]of pairs[a]){const z=sub(t,add(x,y));if(flags[f*N+z]===2){res=rule('forbidden_third',a,t,f,x,y,z);break;}}
 memo.set(k,res);return res;}
 const chosen=[];for(const t of bankrows){const C=axes.map((a,i)=>[a,points[templateBank[13*t+i]]]);let whyNot=-1;for(const[a,v]of C){whyNot=why(a,v);if(whyNot>=0)break;}
 if(whyNot<0){const Q=new Set([...short,...C.filter(q=>q[1]===0).map(q=>q[0])]);for(const x of Q){for(const y of Q)if(y<x){const z=[rep[add(x,y)],rep[sub(x,y)]].find(a=>Q.has(a));if(z!==undefined){whyNot=rule('three_short_collinear',x,y,z);break;}}if(whyNot>=0)break;}}
 chosen.push(whyNot);if(whyNot<0)good.push({basis:[d,s,w],template:t,cells:C.sort((u,v)=>u[0]-v[0])});}grades.push([w,chosen]);
 }
 if(grades.length!==121||seen.size!==N)throw Error('incomplete ambient extension enumeration');
 return {good,grades,rules,bankrows};
}

export function verifyNativeGrades({N,F,add,sub,rep,opp,baseSigned,first,second,flags,negativeMask,templateBank,additional,axis,total,proof}){
 const fail=x=>{throw Error(x)},eq=(v,w)=>v===w||fail('mismatched '+v+' and '+w),dir=x=>rep[x],key=a=>a.slice().sort((u,v)=>u-v).join(',');
 const T=Array.from(baseSigned),previous=[first,second].map(h=>new Map(h));
 for(const [a,t] of [...first,...second,...additional,[axis,total]])for(const b of [dir(a),dir(add(a,t)),dir(sub(a,t))])for(const x of [b,opp[b]]){if(T[x]>=0)eq(T[x],t);T[x]=t;}
 const shortT=new Set(Array.from({length:N},(_,i)=>i).filter(i=>i>0&&i===dir(i)&&T[i]===0)),loc=[];for(let i=1;i<27;i++)if(dir(i)===i)loc.push(i);
 const templates=[];for(let i=0;i<3744;i++)if(templateBank[i*13]===3)templates.push(i);eq(templates.join(','),proof.bankrows.join(','));eq(templates.length,108);
 const V0=[0,axis,opp[axis]].flatMap(x=>[0,total,opp[total]].map(y=>add(x,y))),seen=new Set(V0);eq(seen.size,9);eq(proof.grades.length,121);
 let physical=0,accepted=[],ruleHits=Array(proof.rules.length).fill(0);
 for(const [w,code] of proof.grades){
  if(seen.has(w))fail('overlapping complement '+w);const H=[...V0,...V0.map(q=>add(q,w)),...V0.map(q=>sub(q,w))];
  // The proof encodes its local coordinates as j=i+3k+9l. V0 above has the two fast digits reversed.
  const pts=Array.from({length:27},(_,i)=>{const q=(b,k)=>k===0?0:(k===1?b:opp[b]);return add(q(axis,i%3),add(q(total,Math.floor(i/3)%3),q(w,Math.floor(i/9))));});
  eq(new Set(H).size,27);eq(key(H),key(pts));for(const x of H)seen.add(x);
  const hv=new Set(H),A=new Set(pts.filter(x=>x&&dir(x)===x));eq(A.size,13);
  const flag=(f,x,n)=>{if(!Number.isInteger(f)||f<0||f>=F||!Number.isInteger(x)||x<0||x>=N)fail('coordinate');eq(flags[f*N+x],n);},contains=(s,x)=>s.has(x)||fail('expected member '+x);
  const planeTriple=(a,t,f,x,y,z)=>{eq(new Set([x,y,z]).size,3);for(const u of [x,y,z])flag(f,u,1);for(const u of [sub(x,y),sub(y,z)])contains(hv,u);contains(new Set([dir(sub(x,y)),dir(sub(y,z)),dir(sub(z,x))]),a);eq(add(add(x,y),z),t);};
  function check(index,cells){
   if(!Number.isInteger(index)||index<0||index>=proof.rules.length)fail('invalid rule');ruleHits[index]++;const [type,...v]=proof.rules[index], [a,t,f,x,y,z]=v;
   if(cells===null){
    if(type==='distinct_hosts'){const [h,u,b,miss]=v;eq(new Set([u,b]).size,2);for(const q of [u,b]){contains(A,q);contains(previous[h],q);}contains(A,miss);eq(previous[h].has(miss),false);}
    else if(type==='known_nonshort_space'){const [arm,value,hit,miss]=v;eq(T[arm],value);if(value<=0)fail('short');const line=new Set([arm,dir(value),dir(add(arm,value)),dir(sub(arm,value))]);eq(line.size,4);contains(line,hit);contains(line,miss);contains(A,hit);eq(A.has(miss),false);}
    else if(type==='four_positive_coset'){const [frag,...xx]=v;eq(new Set(xx).size,4);for(const p of xx){flag(frag,p,1);contains(hv,sub(p,xx[0]));}}
    else if(type==='two_mandatory_coset_triples'){planeTriple(a,...v.slice(1,6));planeTriple(a,...v.slice(6,11));if(v[1]===v[6])fail('consistent sums');}
    else fail('space-level rule '+type);return;
   }
   if(type==='three_short_collinear'){const pts=new Set([...shortT,...[...cells].filter(r=>!r[1]).map(r=>r[0])]);eq(new Set(v).size,3);v.forEach(q=>contains(pts,q));contains(new Set([dir(sub(a,t)),dir(add(a,t))]),f);return;}
   eq(cells.get(a),t);
   if(type==='known_value'){eq(T[a],f);if(f<0||f===t)fail('known value');}
   else if(type==='certified_forbidden_cell'){const id=N*a+t;eq((negativeMask[id>>3]>>(id&7))&1,1);}
   else if(type==='forbidden_third'){flag(f,x,1);flag(f,y,1);flag(f,z,2);eq(dir(sub(x,y)),a);eq(add(add(x,y),z),t);}
   else if(type==='mandatory_coset_value'){const [arm,val,other,...v0]=v;if(val===other)fail('same sums');planeTriple(arm,other,...v0);}
   else fail('table-level rule '+type);
  }
  if(typeof code==='number'){check(code,null);physical+=108;continue;}eq(code.length,108);
  for(let i=0;i<108;i++){const ti=templates[i],cs=new Map(loc.map((q,j)=>[dir(pts[q]),pts[templateBank[ti*13+j]]]));eq(cs.size,13);eq(cs.get(axis),total);physical++;
   if(code[i]===-1)accepted.push([...cs].sort((a,b)=>a[0]-b[0]));else check(code[i],cs);}
 }
 eq(seen.size,N);eq(physical,13068);if(ruleHits.some(x=>!x))fail('unused rule');eq(JSON.stringify(accepted.slice().map(c=>JSON.stringify(c)).sort()),JSON.stringify(proof.good.map(h=>JSON.stringify(h.cells)).sort()));return {tested:physical,spaces:121,accepted:accepted.length,primitiveRules:ruleHits.length};
}


export function cosetClassCheck(g,{K,flags,table,byAxis}){const {N,add,sub,opp,rep}=g;const H=[0,...table.flatMap(([d])=>[d,opp[d]])];
 if(H.length!==27||new Set(H).size!==27)throw Error('wrong vector host');
 const known=new Map();let tests=0;
 for(const [dir,t] of table)for(const [f,x,y] of byAxis[dir]){const s=add(x,y);for(const v of H){const z=add(x,v);if(z===x||z===y)continue;const sum=add(s,z),truth=Number(sum===t),id=N*f+z,c=K[id];tests++;
 const argument=[f,x,y,z,Number(truth)],flag=flags[id];if(flag&&flag!== (truth?1:2))return{kind:'existing_membership',argument,flag,tests};
 if(known.has(c)){const old=known.get(c);if(old[4]!==truth)return{kind:'equal_memberships',canonical_class:c,left:old,right:argument,tests};}else known.set(c,argument);}}
 return {kind:'retained',tests,classes:known.size};}

export function checkCosetClash(g,{K,flags,table,witness}){const {N,F,add,sub,opp,rep}=g,H=new Set([0,...table.flatMap(([d])=>[d,opp[d]])]),T=new Map(table);
 function check(row){const [f,x,y,z,sign]=row;if(!(0<=f&&f<F&&0<=x&&x<N&&0<=y&&y<N&&0<=z&&z<N)||new Set([x,y,z]).size!==3)throw Error('not three points');if(flags[f*N+x]!==1||flags[f*N+y]!==1)throw Error('unproved positive pair');if(!H.has(sub(y,x))||!H.has(sub(z,x)))throw Error('different vector cosets');const t=T.get(rep[sub(x,y)]),s=add(x,add(y,z));if(Number(t===s)!==sign)throw Error('wrong signed cell');return {c:K[f*N+z],flag:flags[f*N+z],sign};}
 if(witness.kind==='existing_membership'){const u=check(witness.argument);if(u.flag!==witness.flag||u.flag!==(u.sign?2:1))throw Error('consistent physical status');}
 else if(witness.kind==='equal_memberships'){const u=check(witness.left),v=check(witness.right);if(u.c!==v.c||u.c!==witness.canonical_class||u.sign===v.sign)throw Error('consistent coset class');}else throw Error('no positive contradiction');
 return true;}
