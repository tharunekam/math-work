// Enumerate all 121 ambient vector extensions and all 108 marked balanced local tables.
export function enumerateMandatoryHost(g,{primary,secondary,native,flags,negativeMask,templateBank,additional,axis,total,descending=true}){
 const {N,F,rep,opp,add,sub}=g,d=axis,s=total;
 const T=Int16Array.from(native),hostMaps=[new Map(primary),new Map(secondary)];
 for(const [a,t]of [...primary,...secondary,[1322,0],[271,850],[1121,850],[1308,850],...additional,[d,s]])for(const z of [a,rep[add(a,t)],rep[sub(a,t)]]){if(T[z]>=0&&T[z]!==t)throw Error('inconsistent given signed defects');T[z]=T[opp[z]]=t;}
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
