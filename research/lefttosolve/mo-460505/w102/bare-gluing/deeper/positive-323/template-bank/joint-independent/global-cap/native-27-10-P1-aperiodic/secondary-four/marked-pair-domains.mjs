// D(x) is constant on the three arms of a nonzero line orbit. Its unsigned
// hole lies in that same vector host, and is a nonshort point of no other host.
export function restrictToChosenNativeHosts(g,positiveMask) {
 const {N,rep,opp,add,sub,D}=g,possible=new Uint8Array(positiveMask),owner=new Int16Array(N).fill(-1),short=new Set([1]);
 for(let j=0;j<g.hosts.length;j++)for(const q of g.hosts[j].space){if(g.hosts[j].short.includes(q))short.add(q);else {if(owner[q]>=0)throw Error('two native hosts meet at a nonshort');owner[q]=j;}}
 for(const[a,b]of[[38,85],[119,1310],[314,1260],[423,460],[870,884]])if(short.has(a)||short.has(b)){short.add(a);short.add(b);}
 const zeroBan=new Set;for(const a of short)for(const b of short)if(a<b){zeroBan.add(rep[add(a,b)]);zeroBan.add(rep[sub(a,b)]);}
 const clear=(d,t)=>{const k=N*d+t;possible[k>>3]&=~(1<<(k&7));};
 for(let t=1;t<N;t++){const h=rep[t];
  if(short.has(h)||owner[h]>=0){for(let d=1;d<N;d++)if(d===rep[d]&&(short.has(h)||D[d]!==t))clear(d,t);}
 }
 for(let d=1;d<N;d++)if(d===rep[d]){
  if(zeroBan.has(d)||D[d]>0)clear(d,0);
  if(D[d]>=0)for(let t=0;t<N;t++)if(t!==D[d])clear(d,t);
  else if(short.has(d))for(let t=1;t<N;t++)clear(d,t);
 }
 return possible;
}
// Marked fragment 2 is aperiodic. Its intersection with each nonidentity
// translate, and each translate of the known periodic 27-point fragment 0,
// is either empty, a point, or a full signed design line.
export function surveyMarkedPeriodConsequences(g,physicalFlags,originalPeriodic,possible,aperiodic,requested=null,traceCase=null){
 const {N,add,sub,rep,opp}=g,base=physicalFlags,known=[];
 for(let x=0;x<N;x++)if(base[x]===1)known.push(x);
 const signedOK=(d,t)=>{const i=N*d+t;return !!(possible[i>>3]&(1<<(i&7)));};
 const cosets=g.hosts.map(H=>{const V=[0,...H.space,...H.space.map(x=>opp[x])],C=new Int16Array(N).fill(-1),all=[];for(let x=0;x<N;x++)if(C[x]<0){const P=V.map(y=>add(x,y));for(const p of P)C[p]=all.length;all.push(P);}return [C,all];});
 const allowedList=new Map();
 const byDelta=Array.from({length:N},()=>[]);for(const x of originalPeriodic)for(const y of originalPeriodic)if(x!==y)byDelta[sub(y,x)].push(x);
 function test(assumption){
   const D=new Int16Array(g.D),status=new Uint8Array(base),P=known.slice(),trace=[],record=traceCase===assumption,knownSpaces=new Set,active=new Map;
   let conflict=null,again=true,periodFacts=0,vectorFacts=0,newLabels=0;
   const log=r=>{if(record)trace.push(r);};
   function put(p,v,why){if(conflict||status[p]===v)return;if(status[p]){conflict={type:'opposite memberships',point:p,prior:status[p],forced:v,why};return;}
     status[p]=v;again=true;log([v,p,why]);if(v===1){P.push(p);if(P.length>27)conflict={type:'capacity 28',points:P.slice(0,28)};}}
   function force(d,t,why){const ds=t?[d,rep[add(d,t)],rep[sub(d,t)]]:[d];
    if(!d||ds.some(p=>!p)||t&&new Set(ds).size!==3){conflict={type:'degenerate forced line',d,t,why};return;}
    for(const q of ds){if(!signedOK(q,t)||D[q]>=0&&D[q]!==t){conflict={type:'impossible signed line',q,t,previous:D[q],why};return;}}
    for(const q of ds)if(D[q]<0){D[q]=D[opp[q]]=t;again=true;newLabels++;log(['sum',q,t,why]);}
   }
   function distinctCarrier(a,b,carrier,key,why){if(knownSpaces.has(key)||conflict)return;knownSpaces.add(key);const s=D[sub(a,b)];if(s<0)throw Error('an assumed complete carrier has an unassigned pair');const c=sub(s,add(a,b));
     put(c,1,why);for(const x of carrier)if(x!==a&&x!==b&&x!==c)put(x,2,why);
   }
   put(assumption,1,['assume']);
   while(again&&!conflict){again=false;const previous=P.slice();
    for(let j=1;j<previous.length&&!conflict;j++)for(let i=0;i<j&&!conflict;i++){
      const a=previous[i],b=previous[j],d=sub(b,a),t=D[d];
      if(t>=0)put(sub(t,add(a,b)),1,['join',a,b]);
      for(let s=0;s<cosets.length&&!conflict;s++){const[C,V]=cosets[s],h=C[a];if(h===C[b]){const k='h'+s+','+h;if(!knownSpaces.has(k))vectorFacts++;distinctCarrier(a,b,V[h],k,['fixed vector',s,a,b]);}}
      if(aperiodic)for(const q of byDelta[d]){if(conflict)break;const shift=sub(a,q),canonical=Math.min(shift,add(shift,1),sub(shift,1)),k='p'+canonical;
        if(!knownSpaces.has(k)){periodFacts++;distinctCarrier(a,b,originalPeriodic.map(x=>add(x,shift)),k,['periodic fragment',shift,a,b]);}}
    }
    // A pair in the plane requires a common signed sum on its projective direction.
    // Intersect the available sums across all compulsory pairs on that same axis.
    const qPairs=new Map();
    for(let i=1;i<previous.length;i++)for(let j=0;j<i;j++){
      const a=previous[i],b=previous[j],q=rep[sub(a,b)];if(D[q]>=0)continue;
      if(!qPairs.has(q))qPairs.set(q,[]);qPairs.get(q).push([a,b]);
    }
    for(const [q,B]of qPairs){if(conflict)break;let count=0,single=-1;
      let opts=allowedList.get(q);
      if(!opts){opts=[];for(let t=0;t<N;t++)if(signedOK(q,t)){
        const ds=t?[q,rep[add(q,t)],rep[sub(q,t)]]:[q];if(ds.some(w=>!w||!signedOK(w,t))||t&&new Set(ds).size!==3)continue;
        opts.push(t);
      }allowedList.set(q,opts);}
      for(const t of opts){if(t&&[rep[add(q,t)],rep[sub(q,t)]].some(w=>D[w]>=0&&D[w]!==t))continue;
        if(B.some(([a,b])=>{const z=sub(t,add(a,b));return z===a||z===b||status[z]===2;}))continue;
        single=t;if(++count===2)break;
      }
      if(!count)conflict={type:'no signed sum on a mandatory pair direction',q,pairs:B};
      else if(count===1)force(q,single,['unique common pair sum',q,B]);
    }
    if(conflict)continue;
    if(!aperiodic||conflict)continue;
    const O=new Map;
    for(const x of previous)for(const y of previous)if(x!==y){const d=sub(x,y);if(rep[d]!==d)continue;if(!O.has(d))O.set(d,[]);O.get(d).push(x);}
    for(const[d,E]of O){if(conflict)break;if(E.length<2)continue;const a=E[0],b=E[1],q=rep[sub(a,b)],xy=add(a,b);
      if(E.length>3){conflict={type:'four points in distinct self translates',d,E};break;}
      if(E.length===3)force(q,add(xy,E[2]),['three common self-translate points',d,E]);
      if(conflict)break;
      if(D[q]<0){let unique=-1,number=0;
       for(let t=0;t<N&&number<2;t++)if(signedOK(q,t)){
        const z=sub(t,xy);if(z===a||z===b||status[z]===2||status[sub(z,d)]===2)continue;
        const law=t?[q,rep[add(q,t)],rep[sub(q,t)]]:[q];
        if(law.some(w=>!w||!signedOK(w,t)||D[w]>=0&&D[w]!==t))continue;
        unique=t;number++;
       }
       if(!number){conflict={type:'no possible intersection line',d,a,b,q};break;}
       if(number===1)force(q,unique,['unique intersection line',d,a,b]);
      }
      if(conflict||D[q]<0)continue;
      const z=sub(D[q],xy),L=new Set([a,b,z]);put(z,1,['intersection third',d,a,b]);put(sub(z,d),1,['translated intersection third',d,a,b]);
      for(const x of previous){if(!L.has(x))put(sub(x,d),2,['exact intersection',d,a,b,x]);const y=add(x,d);if(!L.has(y))put(y,2,['translated exact intersection',d,a,b,x]);}
      active.set(d,[...L]);
    }
   }
   return {assumption,conflict,all_members:P,all_exterior:Array.from(status,(s,i)=>s===2?i:-1).filter(i=>i>=0),positive_count:P.length,negative_count:status.reduce((n,x)=>n+ +(x===2),0),vector_carriers:vectorFacts,periodic_carriers:periodFacts,active_self_intersections:active.size,new_signed_assignments:newLabels,trace:record?trace:undefined};
 }
 const cases=requested||Array.from({length:N},(_,i)=>i).filter(i=>base[i]===0);
 return cases.map(test);
}

export function mandatoryMarkedPencils(g,M,state) {
 const {N,rep,D,add,sub}=g,P=[];for(let x=0;x<N;x++)if(state[x]===1)P.push(x);
 const allows=(d,t)=>!!(M[(d*N+t)>>3]&(1<<((d*N+t)&7))),pairs=new Map();
 for(let i=1;i<P.length;i++)for(let j=0;j<i;j++){const a=P[i],b=P[j],d=rep[sub(a,b)];if(D[d]>=0)continue;if(!pairs.has(d))pairs.set(d,[]);pairs.get(d).push([a,b]);}
 const result=[];
 for(const[d,B]of pairs){const sums=[];for(let t=0;t<N;t++){const axes=t?[d,rep[add(d,t)],rep[sub(d,t)]]:[d];if(axes.some(q=>!q||!allows(q,t)||D[q]>=0&&D[q]!==t)||t&&new Set(axes).size!==3)continue;
   if(B.every(([a,b])=>{const z=sub(t,add(a,b));return z!==a&&z!==b&&state[z]!==2;}))sums.push(t);
  }result.push({direction:d,mandatory_pairs:B,sums});}
 return result.sort((a,b)=>a.sums.length-b.sums.length||a.direction-b.direction);
}
