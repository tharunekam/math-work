function forward_tree(p,begin=0,end=Infinity,budget=300000000){
 const m=2*p,M=2**m,mask=M-1,low=2**p-1; if(m>16)throw Error("16 temporal rows supported");
 const rol=(x,h)=>((x<<h)|(x>>>(m-h)))&mask, ror=x=>(x>>>1)|((x&1)<<(m-1));
 const parity=new Uint8Array(M);for(let i=1;i<M;i++)parity[i]=parity[i>>>1]^(i&1);
 const enc=(a,b)=>{let v=rol(a^b,1),u=rol(mask^b,1);for(let k=1;k<m;k*=2){v^=u&rol(v,k);u&=rol(u,k);}if(u!==0 || (ror(v)^(b|v))!==a)throw Error("invalid unique inverse");return v;};
 const roots=[];for(let x=0;x<=low;x++){const w=x|((x^low)<<p);let k=ror(w);let ok=true;while(k!==w){if(k<w){ok=false;break;}k=ror(k);}if(ok)roots.push(w);}
 const runs=[];
 for(let n=begin;n<Math.min(roots.length,end);n++){
  const root=roots[n],stack=[[0,root,0]],leaves=[];let states=0,branched=0,maximum=0,over=false;
  while(stack.length&&!over){let [a,b,k]=stack.pop();for(;;){if(++states>budget){over=true;break;}maximum=Math.max(maximum,k);
   if(b){let c=enc(a,b);a=b;b=c;k++;continue;}
   if(parity[a]){leaves.push({d:k+1,w:a});break;}
   let bit=0,c=0;for(let t=0;t<m-1;t++){bit^=(a>>>t)&1;c|=bit<<(t+1);}
   if((ror(c)^c)!==a)throw Error("invalid branching inverse");stack.push([b,c^mask,k+1]);a=b;b=c;k++;branched++;
  }}
  runs.push({root,states,branched,maximum,budget_exhausted:over,leaves:leaves.sort((x,y)=>x.d-y.d||x.w-y.w)});
 }
 return {p,roots,runs};
}

function anchored(p,root){
 let m=2*p,M=2**m,mask=M-1,rot=w=>(w>>>1)|((w&1)<<(m-1));
 let a=0,b=root,idx=0,seen=new Map(),anchor=null;
 while(!seen.has(a*M+b)){seen.set(a*M+b,idx);if(a===0&&b===mask)anchor=idx;const c=rot(b)^(a|b);b=a;a=c;idx++;}
 return {root,j:anchor,pre:seen.get(a*M+b),cycle:idx-seen.get(a*M+b)};
}

function verify_leaf(p,j,leaf){
 const m=2*p,M=2**m,mask=M-1,q=j+leaf.d;
 const rot=w=>(w>>>1)|((w&1)<<(m-1)),rol=(w,k)=>((w<<k)|(w>>>(m-k)))&mask;
 const a=new Uint32Array(q+1);a[q-1]=0;a[q-2]=leaf.w;
 for(let i=q-3;i>=0;i--)a[i]=rot(a[i+2])^(a[i+1]|a[i+2]);
 if(a[0]!==mask)throw Error("missing leftmost black");
 let prior=1,jumps=[],ones=0;let count=0;
 for(let i=0;i<q;i++){let z=a[i],left=i>=2?a[i-2]:0,mid=i>=1?a[i-1]:0;
   if(rot(z)!==(left^(mid|z)))throw Error("bad actual local equation at "+i);
   if(z&1)ones++;
   let period=1;while(period<m&&rol(z,period)!==z)period*=2;
   if(period>prior){jumps.push([i,period]);prior=period;}
 }
 for(let w=leaf.w;w;w&=w-1)count++;
 if(!(count&1))throw Error("even far driver");
 return {q,w:leaf.w,first_four:jumps,weight_of_driver:count,finite_seed_population:ones,cell_time_checks:q*m};
}

const stages = [];
for (const p of [1,2,4,8]) {
 const {roots} = forward_tree(p,0,0);
 const anchors = roots.map(w=>anchored(p,w));
 const physical = anchors.filter(a=>a.j!==null);
 if(physical.length!==1) throw Error("anchor count");
 const {root,j}=physical[0], i=roots.indexOf(root);
 const tree=forward_tree(p,i,i+1).runs[0];
 if(tree.budget_exhausted) throw Error("incomplete search");
 const witnesses=tree.leaves.map(leaf=>verify_leaf(p,j,leaf));
 stages.push({p,anchors,tree,witnesses});
}
console.log(JSON.stringify(stages,null,2));