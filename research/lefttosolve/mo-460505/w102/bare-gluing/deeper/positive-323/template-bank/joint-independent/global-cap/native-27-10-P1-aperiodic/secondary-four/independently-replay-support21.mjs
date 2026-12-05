export function independentlyDerivePhysicalFacts(g,initial,wanted) {
 const {N,D,rep,opp}=g,pows=[1,3,9,27,81,243,729];
 const add=(a,b)=>pows.reduce((z,p)=>z+p*((Math.floor(a/p)%3+Math.floor(b/p)%3)%3),0),sub=(a,b)=>add(a,add(b,b));
 const hostSpaces=g.hosts.map(h=>({name:[h.support,h.id],origin:[0,...h.space,...h.space.map(p=>add(p,p))],space:new Set(h.space)}));
 const groups=[];
 for(const [f,req]of wanted){const initialF=initial.slice(f*N,(f+1)*N),st=new Uint8Array(initialF),why=new Array(N),first=[];for(let i=0;i<N;i++)if(st[i]===1)first.push(i);
  const piv=Array(7).fill(null),rankWitness=[first[0]];for(const p of first.slice(1)){const x=sub(p,first[0]),v=pows.map(k=>Math.floor(x/k)%3);
   for(let j=0;j<7;j++){if(!v[j])continue;if(piv[j]){const c=v[j];for(let a=j;a<7;a++)v[a]=(v[a]+6-c*piv[j][a])%3;}else{piv[j]=v.map(q=>q*v[j]%3);rankWitness.push(p);break;}}
   if(rankWitness.length===5)break;
  }if(rankWitness.length!==5)throw Error('no rank-four nonvector certificate');
  let changed=true;
  function put(x,v,rule,parents){if(st[x]){if(st[x]!==v)throw Error('contradiction during separate literal replay');return;}st[x]=v;why[x]={point:x,label:v,rule,parents};changed=true;}
  while(changed&&req.some(p=>!st[p])){changed=false;const positive=[];for(let i=N-1;i>=0;i--)if(st[i]===1)positive.push(i);
   for(const a of positive)for(let d=N-1;d>0;d--){if(D[d]<0)continue;const b=add(a,d),c=sub(D[d],add(a,b));if(st[b])put(c,st[b],['signed line',a,b],[[a,1],[b,st[b]]]);}
   for(const H of hostSpaces)for(let i=1;i<positive.length;i++)for(let j=0;j<i;j++){const a=positive[i],b=positive[j];if(!H.space.has(rep[sub(a,b)]))continue;
    const c=sub(D[sub(a,b)],add(a,b));put(c,1,['intersection third',H.name,a,b],[[a,1],[b,1]]);
    for(const u of H.origin){const x=add(a,u);if(x!==a&&x!==b&&x!==c)put(x,2,['vector secant',H.name,a,b],[[a,1],[b,1]]);}
   }
   if(positive.length===27){const S=new Set(positive);for(let x=0;x<N;x++)if(!S.has(x))put(x,2,['capacity'],positive.map(x=>[x,1]));}
  }
  const emitted=new Set,roots=[],derivation=[];function visit(p){if(emitted.has(p))return;emitted.add(p);if(!st[p])throw Error('separate geometric derivation did not reach '+f+','+p);
   const w=why[p];if(!w){roots.push([p,st[p]]);return;}for(const[q,v]of w.parents){if(st[q]!==v)throw Error('invalid dependency');visit(q);}derivation.push(w);
  }for(const p of req)visit(p);groups.push({fragment:f,nonvector_affine_rank_4_points:rankWitness,needed:req.map(x=>[x,st[x]]),input_facts:roots,derivation});
 }
 return groups;
}
