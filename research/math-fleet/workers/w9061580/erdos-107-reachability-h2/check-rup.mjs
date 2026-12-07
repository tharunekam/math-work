function verifyRUP(n,formula,units,proof){
  const clauses=[],W=Array.from({length:2*n+2},()=>[]),vals=new Int8Array(n+1),trail=[];
  const ix=l=>2*Math.abs(l)+(l<0?1:0),sign=l=>vals[Math.abs(l)]*(l>0?1:-1);
  let head=0,unsat=false,propagations=0;
  function put(l){const v=sign(l);if(v)return v===1;vals[Math.abs(l)]=l>0?1:-1;trail.push(l);return true;}
  function append(raw){
    const c=raw.slice(),j=clauses.length;clauses.push(c);
    let a=0;for(let i=0;i<c.length&&a<2;i++)if(sign(c[i])>=0){[c[a],c[i]]=[c[i],c[a]];a++;}
    if(c.length>=2){W[ix(c[0])].push(j);W[ix(c[1])].push(j);}
    if(a===0)return false;
    return a!==1||put(c[0]);
  }
  function propagate(){
    while(head<trail.length){
      const l=trail[head++],w=W[ix(-l)];propagations++;
      let i=0;while(i<w.length){
        const j=w[i],c=clauses[j],s=c[0]===-l?0:1,t=1-s;
        if(c[s]!==-l)throw Error('RUP watcher');
        if(sign(c[t])>0){i++;continue;}
        let k=2;while(k<c.length&&sign(c[k])<0)k++;
        if(k===c.length){if(!put(c[t]))return false;i++;continue;}
        const next=c[k];c[k]=c[s];c[s]=next;w[i]=w[w.length-1];w.pop();W[ix(next)].push(j);
      }
    }
    return true;
  }
  for(const c of formula)if(!append(c)){unsat=true;break;}
  if(!unsat)for(const l of units)if(!put(l)){unsat=true;break;}
  if(!unsat&&!propagate())unsat=true;
  for(const L of proof){
    if(unsat)continue;
    const saved=trail.length;let conflict=false;
    for(const l of L)if(!put(-l)){conflict=true;break;}
    if(!conflict)conflict=!propagate();
    if(!conflict)throw Error('clause does not follow by reverse unit propagation');
    while(trail.length>saved)vals[Math.abs(trail.pop())]=0;head=saved;
    if(!append(L)||!propagate())unsat=true;
  }
  if(!unsat||!proof.length||proof.at(-1).length)throw Error('no checked empty clause');
  return propagations;
}
export {verifyRUP};
