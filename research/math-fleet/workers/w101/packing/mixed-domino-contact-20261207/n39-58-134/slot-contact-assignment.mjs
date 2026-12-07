function contactPattern(state,side){
 const n=state.plus.length, p=state.plus,minus=new Uint8Array(n);
 for(let i=0;i<n;i++)minus[state.minus[i]]=i;
 const covers=[],rows=[],ineq=[],sideSets=[];
 for(let axis=0;axis<2;axis++){
 const edges=Array.from({length:n},()=>[]),incoming=Array.from({length:n},()=>[]);
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++){
 const i=p[a],j=p[b];if(Number(minus[i]>minus[j])!==axis)continue;
 let direct=true;for(let c=a+1;c<b;c++){const l=p[c];if((axis===0&&minus[i]<minus[l]&&minus[l]<minus[j])||(axis===1&&minus[i]>minus[l]&&minus[l]>minus[j])){direct=false;break}}
 if(direct){edges[i].push(j);incoming[j].push(i)}
 }
 const nFace=n+1,wall=n;const from=Array.from({length:nFace},()=>[]),to=Array.from({length:nFace},()=>[]);
 function add(i,j){from[i].push(j);to[j].push(i)}
 for(let i=0;i<n;i++){if(!incoming[i].length)add(wall,i);if(!edges[i].length)add(i,wall);for(let j of edges[i])add(i,j)}
 const connect=Array.from({length:2*nFace},()=>[]);
 for(let i=0;i<=n;i++)for(let j of from[i]){connect[i].push(nFace+j);connect[nFace+j].push(i)}
 const seen=new Set();for(let s=0;s<2*nFace;s++)if(!seen.has(s)){
 const todo=[s],co=new Int16Array(nFace);seen.add(s);while(todo.length){const i=todo.pop();co[i%nFace]+=i<nFace?1:-1;for(const j of connect[i])if(!seen.has(j)){seen.add(j);todo.push(j)}}
 const terms=[];for(let i=0;i<n;i++)if(co[i])terms.push([i,co[i]]);if(terms.length)rows.push({axis,terms,rhs:-side*co[wall],eq:true});
 }
 // The length carried by each participating face cannot exceed the sum of its possible neighbors.
 for(const [L,R] of [[from,to],[to,from]])for(let i=0;i<nFace;i++){
 if(L[i].length>4||L[i].includes(wall)||i===wall)continue;
 const terms=[[i,1],...L[i].map(j=>[j,-1])];
 ineq.push({axis,terms,rhs:0,eq:false});
 }
 sideSets.push([from[wall],to[wall]]);covers.push(edges);
 }
 const corners=[];for(const xs of sideSets[0])for(const ys of sideSets[1])corners.push(xs.filter(i=>ys.includes(i)));
 return {covers,rows,ineq,sideSets,corners};
}

function slotSystem(state,side,contactPattern) {
  const contact=contactPattern(state,side),n=state.plus.length;
  const constraints=[];
  function add(axis,terms,rhs,eq=false){
    const sum=new Map();
    for(const [i,c] of terms)sum.set(i,(sum.get(i)??0)+c);
    const reduced=[...sum].filter(([,v])=>v).sort((a,b)=>a[0]-b[0]);
    if(!reduced.length)return;
    constraints.push({axis,terms:reduced,rhs,eq});
  }
  for(const r of [...contact.rows,...contact.ineq])add(r.axis,r.terms,r.rhs,r.eq);
  for(let axis=0;axis<2;axis++){
    const edges=contact.covers[axis],from=Array.from({length:n},()=>[]),to=Array.from({length:n},()=>[]);
    for(let i=0;i<n;i++)for(const j of edges[i]){from[i].push(j);to[j].push(i)}
    function path(i,walk){
      if(edges[i].length)for(const j of edges[i])path(j,[...walk,j]);
      else add(1-axis,walk.map(v=>[v,1]),side);
    }
    for(let i=0;i<n;i++)if(!to[i].length)path(i,[i]);
    for(const transit of [from,to]){
      const options=transit.map(a=>new Set(a));
      for(let i=0;i<n;i++)if(options[i].size)for(let j=0;j<i;j++)if(options[j].size){
        if(![...options[i]].some(v=>options[j].has(v)))continue;
        const union=[...new Set([...options[i],...options[j]])];
        // A singleton face inequality is already present. Closely shared neighborhoods yield additional Hall cuts.
        if(union.length<=4)add(axis,[[i,1],[j,1],...union.map(v=>[v,-1])],0);
      }
    }
  }
  const seen=new Set();return constraints.filter(q=>{const key=JSON.stringify(q);if(seen.has(key))return false;seen.add(key);return true});
}

function orientationForSlots(labels,side,constraints){
 const n=labels.length,full=(1<<n)-1,rs=[];
 function pop(a){a=a-((a>>>1)&0x55555555);a=(a&0x33333333)+((a>>>2)&0x33333333);return (((a+(a>>>4))&0x0f0f0f0f)*0x01010101)>>>24}
 function row(p,m,b){
  const count=pop(p|m);
  if(b<0)return false;
  if(b<count)rs.push([p,m,b,count]);
  return true;
 }
 for(const q of constraints){let rhs=q.rhs,p=0,m=0;
   for(const [i,c] of q.terms){
     rhs-=c*(labels[i]+(q.axis===0?1:0));
     if(Math.abs(c)!==1)throw Error("nonunit signed label charge");
     if((q.axis===0?-c:c)>0)p|=1<<i;else m|=1<<i;
   }
   if(!row(p,m,rhs+pop(m)))return{nodes:0};
   if(q.eq&&!row(m,p,-rhs+pop(p)))return{nodes:0};
 }
 let nodes=0;
 function search(on,off){
   nodes++;
   let old=-1;
   while(old!==(on|off)){
     old=on|off;
     for(const [p,m,b] of rs){const used=pop((p&on)|(m&off));if(used>b)return null;
       if(used===b){off|=p&~on;on|=m&~off;if(on&off)return null;}
     }
   }
   const free=full&~(on|off);if(!free)return on;
   let best=Infinity,choice=0;
   for(const [p,m,b] of rs){const varset=(p|m)&free;if(!varset)continue;
     const slack=b-pop((p&on)|(m&off)),size=pop(varset);
     if(slack>=size)continue;const score=slack+size/50;
     if(score<best){best=score;choice=varset&-varset;}
   }
   if(!choice)return on;
   const zero=search(on,off|choice);if(zero!==null)return zero;return search(on|choice,off);
 }
 const result=search(0,0);return result===null?{nodes}:{nodes,turn:labels.map((_,i)=>(result>>>i)&1)};
}

function permuteSlots(labels,side,state,rows,orderLimit,options={}){
 const n=labels.length,inventory=labels.slice(),offset=options.offset??0,end=options.end??Infinity,checks=[];
 for(const r of rows){const coeff=new Int8Array(n);let low=0,high=0,base=0;for(const [i,c] of r.terms){coeff[i]=c;base+=labels[i]*c;if(c>0)high+=c;else low+=c}
 checks.push({coeff,base,upper:r.rhs-low,lower:r.eq?r.rhs-high:-Infinity,len:r.terms.length})
 }
 checks.sort((a,b)=>Math.max(b.base-b.upper,b.lower-b.base)-Math.max(a.base-a.upper,a.lower-a.base)||a.len-b.len);
 let subsets=0,possibleSets=0,perms=0,systems=0,orientationNodes=0,answer=null;
 const sub=[],source=[],used=new Uint8Array(orderLimit);
 function visit(){
   const idx=subsets++;
   if(idx<offset||idx>=end)return;
   const m=sub.length,nums=sub.map(i=>labels[i]).sort((a,b)=>a-b);
   const local=[];
   for(const q of checks){let neg=0,pos=0,base=q.base;
     for(const i of sub){const c=q.coeff[i];base-=c*labels[i];if(c>0)pos++;if(c<0)neg++}
     let lo=base,hi=base;
     for(let i=0;i<pos;i++){lo+=nums[i];hi+=nums[m-1-i]}
     for(let i=0;i<neg;i++){lo-=nums[m-1-i];hi-=nums[i]}
     if(lo>q.upper||hi<q.lower)return;
     if(hi>q.upper||lo<q.lower)local.push({co:sub.map(i=>q.coeff[i]),lo:q.lower-base,hi:q.upper-base});
   }
   possibleSets++;
   function move(i){
     if(i===m){
       perms++;
       for(const q of local){let b=0;for(let j=0;j<m;j++)b+=q.co[j]*source[j];if(b<q.lo||b>q.hi)return}
       for(let j=0;j<m;j++)inventory[sub[j]]=source[j];
       systems++;const sol=orientationForSlots(inventory,side,rows);orientationNodes+=sol.nodes;
       if(sol.turn)answer={inventory:[...inventory],turn:sol.turn};return;
     }
     for(let j=0;j<m&&!answer;j++)if(j!==i&&!used[j]){used[j]=1;source[i]=labels[sub[j]];move(i+1);used[j]=0;}
   }
   move(0);
   for(const i of sub)inventory[i]=labels[i];
 }
 function choose(start){
   if(answer)return;
   if(sub.length===orderLimit){visit();return;}
   for(let i=start;i<=n-(orderLimit-sub.length);i++){sub.push(i);choose(i+1);sub.pop();if(answer)break;}
 }
 choose(0);
 return{orderLimit,offset,end:Number.isFinite(end)?end:null,subsets,possibleSets,perms,systems,orientationNodes,answer};
}

function boundedSlotLabels(labels,side,rows,seed,maxDiff,nodeLimit){
 const n=labels.length,full=(1<<n)-1,ranked=labels.slice().sort((a,b)=>a-b),le=[];
 for(let k=0;k<=side*4;k++){let mask=0;for(let j=0;j<n;j++)if(ranked[j]<=k)mask|=1<<j;le[k]=mask;}
 const below=k=>k<0?0:k>=le.length?full:le[k],head=m=>31-Math.clz32(m&-m),tail=m=>31-Math.clz32(m),initial=seed.map(k=>below(k+maxDiff)&~below(k-maxDiff-1));
 const sys=rows.map(r=>{let pos=0,neg=0;for(const [,c] of r.terms){if(c>0)pos++;else neg++}return{terms:r.terms,lower:r.eq?r.rhs-pos:-1e6,upper:r.rhs+neg}}).sort((a,b)=>a.terms.length-b.terms.length);
 let nodes=0,capped=false,leaves=0,flips=0,matches=0,prunes=0,answer=null;
 function pop(x){x-=x>>>1&0x55555555;x=(x&0x33333333)+(x>>>2&0x33333333);return (((x+(x>>>4))&0x0f0f0f0f)*0x01010101)>>>24}
 function visit(D){
   if(answer||capped)return;
   if(++nodes>nodeLimit){capped=true;return}
   let changed=true;
   while(changed){
     changed=false;let fixed=0;
     for(const m of D){if(!m)return;if(!(m&(m-1))){if(fixed&m)return;fixed|=m}}
     for(let i=0;i<n;i++)if(D[i]&(D[i]-1)){const m=D[i]&~fixed;if(!m)return;if(m!==D[i]){D[i]=m;changed=true}}
     const eligible=new Int32Array(n);
     for(let i=0;i<n;i++)for(let m=D[i];m;m&=m-1)eligible[head(m)]|=1<<i;
     for(let j=0;j<n;j++){const m=eligible[j];if(!m)return;if(!(m&(m-1))){const i=head(m),only=1<<j;if(D[i]!==only){D[i]=only;changed=true}}}
     for(const q of sys){
       let low=0,high=0;for(const [i,c] of q.terms){const m=D[i],a=ranked[head(m)],b=ranked[tail(m)];low+=c>0?a:-b;high+=c>0?b:-a}
       if(low>q.upper||high<q.lower)return;
       if(low>=q.lower&&high<=q.upper)continue;
       const upSlack=q.upper-low,downSlack=high-q.lower;
       // Each candidate must still attain the range even if all other slots independently choose their extrema.
       for(const [i,c] of q.terms){const m=D[i],a=ranked[head(m)],b=ranked[tail(m)],limit=c>0?below(a+upSlack)&~below(b-downSlack-1):below(a+downSlack)&~below(b-upSlack-1);
       const v=m&limit;if(!v)return;if(v!==m){D[i]=v;changed=true;prunes++}}
     }
   }
   let best=-1,count=100;for(let i=0;i<n;i++){let v=pop(D[i]);if(v>1&&v<count){best=i;count=v}}
   if(best===-1){
     leaves++;const actual=D.map(m=>ranked[head(m)]),q=orientationForSlots(actual,side,rows);flips+=q.nodes;if(q.turn)answer={inventory:actual,turn:q.turn};return;
   }
   const assigned=new Int8Array(n).fill(-1);
   function augment(i,seen){for(let v=D[i];v;v&=v-1){const j=head(v);if(seen[j])continue;seen[j]=1;if(assigned[j]<0||augment(assigned[j],seen)){assigned[j]=i;return true}}return false}
   for(let i=0;i<n;i++)if(!augment(i,new Uint8Array(n)))return;
   matches++;
   const values=[];for(let v=D[best];v;v&=v-1)values.push(head(v));
   values.sort((a,b)=>Math.abs(ranked[a]-seed[best])-Math.abs(ranked[b]-seed[best])||a-b);
   for(const j of values){const local=D.slice();local[best]=1<<j;visit(local);if(capped||answer)return}
 }
 visit(initial);
 return{maxDiff,nodeLimit,nodes,capped,leaves,orientationNodes:flips,matchCalls:matches,prunes,answer};
}

export {contactPattern,slotSystem,orientationForSlots,permuteSlots,boundedSlotLabels};
