function verifyComponent({add,sub,opp,rep,native,flags,primary,secondary,extra,additionalHosts,witness}) {
  const N=2187,need=(v,why)=>{if(!v)throw Error(why);};
  const T=Int16Array.from(native),H=[];
  for(const h of [primary,secondary,...additionalHosts]){
    const points=new Set([0]);for(const[d,t]of h){need(T[d]<0||T[d]===t,'signed vector compatibility');T[d]=T[opp[d]]=t;points.add(d);points.add(opp[d]);}need(points.size===27,'27-point vector plane');H.push(points);
  }
  for(const[d,t]of extra){need(T[d]<0||T[d]===t,'known scalar compatibility');T[d]=T[opp[d]]=t;}
  const [d,t]=witness.pencil,L=witness.line;
  need(T[d]===t && L.length===3 && L[0]===0 && L[1]===d && L[2]===sub(t,d) && new Set(L).size===3,'actual common line');
  const owner=new Map(); const group=x=>owner.get(x)||new Set([x]);
  for(const row of witness.events){
    const [x,y,rule,...data]=row;need(!L.includes(x)&&!L.includes(y)&&x!==y,'distinct off-line endpoints');
    if(rule===0){
      const [l]=data;need(L.includes(l)&&T[rep[sub(l,x)]]===add(l,add(x,y)),'third on line through a pencil point');
    }else if(rule===1){
      const [f,s,l,m]=data;need(l!==m&&L.includes(l)&&L.includes(m),'shared two points of common line');
      for(const z of [x,y,l,m])need(flags[f*N+sub(z,s)]===1,'translated compulsory fragment incidence');
    }else if(rule===2){
      const h=H[data[0]];need(h && [...L,x,y].every(z=>h.has(z)),'pair and entire pencil line lie in the required vector plane');
    }else if(rule===3){
      const [z]=data;need(x!==z&&!L.includes(z)&&group(x).has(z),'old off-line component justified');
      need(T[rep[sub(x,z)]]===add(x,add(y,z)),'third of a determined internal join');
    }else throw Error('unknown rule');
    const a=group(x),b=group(y);need(!a.has(y),'nonredundant witness');
    for(const u of b)a.add(u);for(const u of a)owner.set(u,a);
  }
  const proved=[...group(witness.points[0])].sort((a,b)=>a-b);
  need(JSON.stringify(proved)===JSON.stringify(witness.points)&&witness.required_pair.every(x=>proved.includes(x)),'component exceeds capacity 27 minus 3');
  return witness.events.length;
}


export function verifyPhysicalStatusPath(g,{K,flags,first,second,extra,proof}){const {N,add,sub,rep,opp}=g,T=Int16Array.from(g.D);for(const[d,t]of [...first,...second,...extra])T[d]=T[opp[d]]=t;const need=(b,r)=>{if(!b)throw Error(r);};const ck=verifyComponent,ver={...g,native:g.D,flags,primary:first,secondary:second,additionalHosts:[],extra};
 need(flags[proof.known_positive]===1&&flags[proof.known_exterior]===2,'initial positive/exterior');let active=K[proof.known_positive],joins=0;
 for(const e of proof.edges){const[i,j]=e.cells,[d,t]=e.pencil,L=[0,d,sub(t,d)];need(T[d]===t&&new Set(L).size===3,'line');const [f,w,q]=e.owners[0];for(const[o,s,u]of e.owners){need(!L.includes(u)&&flags[o*N+sub(u,s)]===1,'off-line owner');need(L.filter(l=>flags[o*N+sub(l,s)]===1).length>=2,'owner contains line');}
 let required;if(e.kind===1){need(e.owners.length===1&&Math.floor(i/N)===f&&Math.floor(j/N)===f,'owner-one same fragment');required=[add(i%N,w),add(j%N,w)];}
 else {need(e.owners.length===2,'two owners');const[h,v,p]=e.owners[1];need(Math.floor(i/N)===f&&Math.floor(j/N)===h,'translated fragment labels');if(e.kind===2){need(add(i%N,w)===add(j%N,v),'same translated physical point');required=[q,p];}else{need(e.kind===3&&add(i%N,w)===p&&add(j%N,v)===q,'cross-owner incidences');}}
 if(required){need(JSON.stringify(e.component.pencil)===JSON.stringify(e.pencil)&&JSON.stringify(e.component.line)===JSON.stringify(L)&&required.every(u=>!L.includes(u)),'same physical pencil');need(JSON.stringify(required)===JSON.stringify(e.component.required_pair),'component endpoint accounting');joins+=ck({...ver,witness:e.component});}
 const a=K[i],b=K[j];need(active===a||active===b,'unlinked physical classes');active=active===a?b:a;
 }need(active===K[proof.known_exterior],'not an exterior endpoint');return{edges:proof.edges.length,off_line_joins:joins};}
