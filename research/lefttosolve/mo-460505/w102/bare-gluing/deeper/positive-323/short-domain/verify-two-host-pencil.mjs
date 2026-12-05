// Independent literal replay of each join in an overfull pencil component.
export function verifyTwoHostPencil({add,sub,opp,rep,native,flags,primary,secondary,extra,witness}) {
  const N=2187,need=(v,why)=>{if(!v)throw Error(why);};
  const T=Int16Array.from(native),H=[];
  for(const h of [primary,secondary]){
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
  need(JSON.stringify(proved)===JSON.stringify(witness.points)&&proved.length>=25,'component exceeds capacity 27 minus 3');
  return witness.events.length;
}
