// Necessary compatibility of a marked nonvector plane with all required native vector supports.
export function nativeSupportScreen(supports,{withIds=false,propagateSigned=false}={}) {
  const banks=supports.map(rows=>rows.map(row=>{
    const cells=row.cells.map(([d,t])=>[d,t]);
    if(cells.length!==13 || new Set(cells.map(([d])=>d)).size!==13)
      throw Error('Malformed native table.');
    return {id:row.id,cells,table:new Map(cells)};
  }));
  if(!banks.length || banks.some(rows=>!rows.length)) throw Error('Missing mandatory support rows.');
  return ({points,inside,allowed,state,axis,plus,minus,legal,implications,cascade})=>{
    const groups=new Map();
    for(let i=1;i<points.length;i++)for(let j=0;j<i;j++){
      const a=points[i],b=points[j],d=axis(a,b);
      if(!groups.has(d))groups.set(d,[]);
      groups.get(d).push([i,j,plus(a,b)]);
    }
    const mandatory=new Set();
    const counts=[],survivorIds=[],restrictions=[];
    for(let support=0;support<banks.length;support++){
      let tally=0,common,shared;
      const ids=[];
      const failures={};
      for(const {id,cells,table} of banks[support]){
        if(cells.some(([d,t])=>!legal(d,t))){failures.sign=(failures.sign||0)+1;continue;}
        let reason=null;
        const extra=[], degree=new Uint8Array(27);
        function add(x) {
          if(inside[x]||extra.includes(x)||reason)return;
          if(!allowed[x]){reason='outside';return}
          if(points.length+extra.length>=27){reason='capacity';return}
          extra.push(x);
        }
        for(const [d,t] of cells){
          for(const [i,j,p] of groups.get(d)||[]){
            if(++degree[i]>=3 || ++degree[j]>=3){reason='four-in-coset';break;}
            add(minus(t,p));
            if(reason)break;
          }
          if(reason)break;
        }
        for(let i=0;i<extra.length&&!reason;i++){
          const x=extra[i],idx=points.length+i;
          for(const y of cascade.get(x)||[])add(y);
          for(const y of implications[x]||[])add(y);
          for(let j=0;j<idx&&!reason;j++){
            const y=j<points.length?points[j]:extra[j-points.length];
            const d=axis(x,y);
            let t=state[d];
            if(table.has(d)) {
              if(++degree[idx]>=3||++degree[j]>=3){reason='four-in-coset';break;}
              t=table.get(d);
            }
            if(t>=0)add(minus(t,plus(x,y)));
          }
        }
        if(reason){failures[reason]=(failures[reason]||0)+1;continue;}
        if(propagateSigned){
          if(!shared)shared=new Map(cells.map(([d,t])=>[d,new Set([t])]));
          else for(const [d,values] of shared){
            if(table.has(d))values.add(table.get(d));
            else shared.delete(d);
          }
        }
        tally++;
        if(withIds)ids.push(id);
        common=common===undefined?extra:common.filter(x=>extra.includes(x));
      }
      counts.push(tally);
      if(withIds)survivorIds.push(ids);
      if(shared)for(const [d,values] of shared)restrictions.push([d,[...values].sort((a,b)=>a-b)]);
      if(!tally)return {terminal:['empty-native-support',support,failures],mandatory:[],counts,survivorIds};
      for(const x of common||[])mandatory.add(x);
    }
    return {terminal:null,mandatory:[...mandatory],counts,survivorIds,...(propagateSigned?{restrictions}:{})};
  };
}
