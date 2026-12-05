// Marked fragment 2 is aperiodic. Its intersection with each nonidentity
// translate, and each translate of the known periodic 27-point fragment 0,
// is either empty, a point, or a full signed design line.
export function surveyMarkedPeriodConsequences(g,physicalFlags,originalPeriodic,possible,aperiodic,requested=null,traceCase=null){
 const {N,add,sub,rep,opp}=g,base=physicalFlags,known=[];
 for(let x=0;x<N;x++)if(base[x]===1)known.push(x);
 const signedOK=(d,t)=>{const i=N*d+t;return !!(possible[i>>3]&(1<<(i&7)));};
 const cosets=g.hosts.map(H=>{const V=[0,...H.space,...H.space.map(x=>opp[x])],C=new Int16Array(N).fill(-1),all=[];for(let x=0;x<N;x++)if(C[x]<0){const P=V.map(y=>add(x,y));for(const p of P)C[p]=all.length;all.push(P);}return [C,all];});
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
   return {assumption,conflict,positive_count:P.length,negative_count:status.reduce((n,x)=>n+ +(x===2),0),vector_carriers:vectorFacts,periodic_carriers:periodFacts,active_self_intersections:active.size,new_signed_assignments:newLabels,trace:record?trace:undefined};
 }
 const cases=requested||Array.from({length:N},(_,i)=>i).filter(i=>base[i]===0);
 return cases.map(test);
}
