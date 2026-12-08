function windowTest(h,w,holes,limit=1000000) {
  const rows=new Uint32Array(h+2),raw=(1<<w)-1,pass=Array.from({length:h*w},()=>[]);
  for(const [x,y] of holes) if(x<h && y<w) rows[x]|=1<<y;
  for(let x=0;x<h;x++) for(let y=0;y<w;y++) for(const a of [0,2]) for(const b of [0,2]) {
    const t=[x,1<<(y+b),1<<(y+b),1<<(y+b)];
    t[1+a]=7<<y;
    if(rows[x]&t[1] || rows[x+1]&t[2] || rows[x+2]&t[3]) continue;
    for(let s=0;s<3 && x+s<h;s++) for(let j=y;j<Math.min(w,y+3);j++)
      if(t[s+1]&(1<<j))pass[(x+s)*w+j].push(t);
  }
  const free=t=>!(rows[t[0]]&t[1] || rows[t[0]+1]&t[2] || rows[t[0]+2]&t[3]);
  let nodes=0;
  const witness=[];
  function visit(){
    if(++nodes>limit) return null;
    let best=null;
    for(let i=0;i<h;i++) {
      let z=raw&~rows[i];
      while(z){
        const bit=z&-z,j=31-Math.clz32(bit); z^=bit;
        const cand=[];
        for(const t of pass[i*w+j]) if(free(t)){
          cand.push(t);
          if(best && cand.length>=best.length) break;
        }
        if(!best || cand.length<best.length)best=cand;
        if(!best.length)return false;
      }
    }
    if(!best)return true;
    for(const t of best){
      const x=t[0];
      rows[x]^=t[1]; rows[x+1]^=t[2]; rows[x+2]^=t[3];
      const ok=visit();
      if(ok===true){witness.push(t);return true;}
      rows[x]^=t[1]; rows[x+1]^=t[2]; rows[x+2]^=t[3];
      if(ok===null)return null;
    }
    return false;
  }
  const ok=visit();return {ok,nodes,witness};
}
export {windowTest};
