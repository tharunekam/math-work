
function independentMarkedV(W){
  const n=10,full=1023,z=65-W.ordinary.length,requested=94-W.ordinary.length;
  function pop(mask){let n=0;for(;mask;mask&=mask-1)n++;return n;}
  const count=new Uint8Array(1024);for(let m=1;m<=full;m++)count[m]=1+count[m&(m-1)];
  const ord=new Set(W.ordinary),s=Array.from({length:n},(_,v)=>W.ordinary.filter(t=>t&(1<<v)).length-18);
  if(s.some(v=>v<0||v>3))throw Error("range of W degree");
  const pairs=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)pairs.push({i,j,p:(1<<i)|(1<<j)});
  const degree=W.rows.map(pop);
  const totals={forkChoices:0,markedChoices:0,pairChoices:0,k4Free:0};
  const vertexMask=1<<10;
  for(let I=0;I<=full;I++){
    const available=full^I,base=Array(n).fill(0);let directed=0;
    for(let i=0;i<n;i++)if(I&(1<<i)){
      directed+=degree[i];
      for(let bits=W.rows[i];bits;bits&=bits-1){const v=31-Math.clz32(bits&-bits);base[i]++;base[v]++;}
    }
    for(let O=available;;O=(O-1)&available){
      const k=count[O];
      if(directed+k*(k-1)/2===45-requested-2){
        totals.forkChoices++;
        const forced=base.map((v,j)=>v+((O&(1<<j))?k-1:0)),marked=[];
        let columnA=0,rOne=0,rTwo=0,bad=false;
        for(let j=0;j<n;j++){
          let matches=0;
          for(let h=0;h<=1;h++)for(let m=0;m<=1;m++){
            const remaining=s[j]-m;
            if(remaining<0||remaining>2)continue;
            if(9-forced[j]-h!==6+2*h-remaining)continue;
            matches++;if(h)marked.push(j);
            columnA+=m;if(remaining===1)rOne++;if(remaining===2)rTwo++;
          }
          if(matches!==1){bad=true;break;}
        }
        if(!bad&&marked.length===4&&columnA===5-z&&rOne%2===0&&rTwo+rOne/2===5-z){
          totals.markedChoices++;
          const masks=marked.map(v=>1<<v);
          const possibilities=[[masks[0]|masks[1],masks[2]|masks[3]],[masks[0]|masks[2],masks[1]|masks[3]],[masks[0]|masks[3],masks[1]|masks[2]]];
          for(const holePairs of possibilities){
            const lifted=W.rows.map((row,i)=>row|((I&(1<<i))?vertexMask:0)).concat([O]);
            let invalid=false;
            for(const hole of holePairs){
              const triple=hole|vertexMask;
              for(let bits=triple;bits;bits&=bits-1){
                const bit=bits&-bits,v=31-Math.clz32(bit),other=triple^bit;
                if((lifted[v]&other)===other)invalid=true;
              }
            }
            if(invalid)continue;
            totals.pairChoices++;
            const newOrdinary=new Set(W.ordinary);
            for(const {p} of pairs){
              if(holePairs.includes(p))continue;
              const triple=p|vertexMask;
              let fork=false;
              for(let bits=triple;bits;bits&=bits-1){const bit=bits&-bits,v=31-Math.clz32(bit),other=triple^bit;if((lifted[v]&other)===other)fork=true;}
              if(!fork)newOrdinary.add(triple);
            }
            if(newOrdinary.size!==94)throw Error("marked rebuilt V size");
            let tetrahedron=false;
            for(const old of W.ordinary){
              let newEdges=0;
              for(let bits=old;bits;bits&=bits-1)if(newOrdinary.has((old^(bits&-bits))|vertexMask))newEdges++;
              if(newEdges===3){tetrahedron=true;break;}
            }
            if(!tetrahedron)totals.k4Free++;
          }
        }
      }
      if(!O)break;
    }
  }
  return totals;
}

module.exports={independentMarkedV};
