// Build a bounded integer rectangle packing using the order encoding.
// The MiniSat instance uses one-based signed literals in its public JS API.
export function packRectangles(S, inventory, fixed, library, options = {}) {
  const dimensions = new Map(inventory.map(([id,u,v])=>[id,[Math.min(u,v),Math.max(u,v)]]));
  const labels=inventory.map(p=>p[0]);
  const begin = Date.now();
  const solver = new library.MinisatSolver();
  const variable = () => solver.new_var() + 1;
  const one = variable();
  solver.add_clause([one]);
  let clauses = 1;
  function clause(...ls) {
    if (ls.includes(one)) return;
    const a = [...new Set(ls.filter(x => x !== -one))];
    if (a.some(x => a.includes(-x))) return;
    solver.add_clause(a);
    clauses++;
  }
  function constant(value) { return value ? one : -one; }
  function chain(lo, hi) {
    const xs = Array.from({length: Math.max(0, hi-lo)}, variable);
    for (let i=1; i<xs.length; i++) clause(-xs[i],xs[i-1]);
    return t => t <= lo ? one : t > hi ? -one : xs[t-lo-1];
  }
  function axis(min, max, k, delta, extra) {
    const start = chain(min,max);
    const end = chain(min+k,Math.min(S,max+k+delta));
    for (let t=min+k+1;t<=max+k+delta;t++) {
      // end >= t iff start >= t-k or (extra and start >= t-k-delta).
      const y=end(t), a=start(t-k), b=start(t-k-delta);
      clause(-a,y); clause(-extra,-b,y);
      clause(-y,a,extra); clause(-y,a,b);
    }
    return {start,end};
  }
  if (!Number.isInteger(S) || S<1 || inventory.some(([id,u,v])=>![id,u,v].every(Number.isSafeInteger)||u<1||v<1||u>S||v>S) ||
      new Set(labels).size!==labels.length || new Set(fixed.map(p=>p[0])).size!==fixed.length ||
      fixed.some(p=>!labels.includes(p[0]))) throw Error('invalid inventory');
  const byK = new Map(fixed.map(p=>[p[0],p]));
  const shapes = labels.map(id => {
    const [k,l]=dimensions.get(id),delta=l-k;
    const f = byK.get(id);
    if (f) {
      const [,x,y,w,h]=f;
      if (!((w===k&&h===l)||(w===l&&h===k)) || x<0 || y<0 || x+w>S || y+h>S)
        throw Error('invalid fixed rectangle');
      const exact=(a,b)=>({start:t=>constant(a>=t),end:t=>constant(b>=t)});
      return {k:id,short:k,long:l,wide:constant(w>h),x:exact(x,x+w),y:exact(y,y+h),fixed:f};
    }
    const wide=delta?variable():-one, b=options.bounds?.[id]??[0,S-k,0,S-k];
    return {k:id,short:k,long:l,wide,x:axis(b[0],b[1],k,delta,wide),y:axis(b[2],b[3],k,delta,-wide)};
  });
  let coordinateClauses=0;
  if(options.positionFactory){
    if(inventory.reduce((v,r)=>v+r[1]*r[2],0)!==S*S)throw Error('line supports require exact area');
    const directions=shapes.map(p=>p.fixed?[[p.fixed[3],p.fixed[4]]]:
      p.short===p.long?[[p.short,p.long]]:[[p.short,p.long],[p.long,p.short]]);
    const positions=options.positionFactory(S,inventory,directions);
    for(let i=0;i<shapes.length;i++){
      const p=shapes[i];
      for(const [w,h] of directions[i]){
        const active=w===p.short?-p.wide:p.wide;
        for(const [axis,len,ord] of [[0,w,p.x],[1,h,p.y]]){
          let low=-1;
          for(let a=0;a<=S-len+1;a++){
            if(a<=S-len&&!positions.permits(axis,i,len,a)){if(low<0)low=a;}
            else if(low>=0){
              clause(-active,-ord.start(low),ord.start(a));
              coordinateClauses++;low=-1;
            }
          }
        }
      }
    }
  }
  function before(a,b) {
    const required=[];
    for(let t=1;t<=S;t++) {
      const e=a.end(t),s=b.start(t);
      if(e===-one || s===one || e===s)continue;
      if(e===one && s===-one)return -one;
      required.push([e,s]);
    }
    if(!required.length)return one;
    const lit=variable();
    for(const [e,s] of required)clause(-lit,-e,s);
    return lit;
  }
  for(let i=0;i<shapes.length;i++)for(let j=0;j<i;j++) {
    const a=shapes[i], b=shapes[j];
    if (a.fixed || b.fixed) {
      const f = a.fixed ? a.fixed : b.fixed, p = a.fixed ? b : a;
      const [,x,y,w,h]=f;
      clause(-p.x.end(x+1),p.x.start(x+w),-p.y.end(y+1),p.y.start(y+h));
    } else {
      clause(before(a.x,b.x),before(b.x,a.x),before(a.y,b.y),before(b.y,a.y));
    }
  }
  // Every unit cell must have a covering tile when total tile area is S².
  // Propagate selected cells explicitly. The disjointness clauses already
  // ensure uniqueness. Any chosen subset of cells gives a necessary condition.
  function conjunction(ls) {
    if(ls.includes(-one))return -one;
    const a=[...new Set(ls.filter(x=>x!==one))];
    if(!a.length)return one;
    if(a.length===1)return a[0];
    const v=variable();
    for(const l of a)clause(-v,l);
    return v;
  }
  if(options.cells?.length) {
    if(inventory.reduce((a,p)=>a+p[1]*p[2],0)!==S*S)throw Error('coverage requires exact area');
    const cachedX=new Map(),cachedY=new Map();
    const stripe=(map,c,axis)=> {
      if(!map.has(c))map.set(c,shapes.map(p=>conjunction([-p[axis].start(c+1),p[axis].end(c+1)])));
      return map.get(c);
    };
    for(const [x,y] of options.cells) {
      if(!Number.isInteger(x)||!Number.isInteger(y)||x<0||x>=S||y<0||y>=S)throw Error('invalid cell');
      const xs=stripe(cachedX,x,'x'),ys=stripe(cachedY,y,'y');
      clause(...xs.map((a,i)=>conjunction([a,ys[i]])));
    }
  }
  let lineStats;
  if(options.lines?.length){
    if(inventory.reduce((v,r)=>v+r[1]*r[2],0)!==S*S)throw Error('line sums require exact area');
    if(!options.lineEncoder)throw Error('supply the exact line encoder');
    lineStats=options.lineEncoder({S,shapes,variable,clause,one},options.lines);
  }
  const vars=solver.nvars(),encodedMs=Date.now()-begin;
  const result={side:S,labels,fixed,vars,clauses,encodedMs,...(lineStats?{lineStats}:{}),...(options.positionFactory?{coordinateClauses}:{})};
  try{
    options.beforeSolve?.();
    const sat=solver.solve();
    result.status=sat?'SAT':'UNSAT';
    if(sat) {
      const model=solver.get_model(), value=l=>(model[Math.abs(l)-1]===1)===(l>0);
      const pos=a=>{let t=0;while(t<S&&value(a.start(t+1)))t++;return t;};
      result.tiles=shapes.map(p=>[p.k,pos(p.x),pos(p.y),value(p.wide)?p.long:p.short,value(p.wide)?p.short:p.long]);
    }
  }catch(e) {
    if(e?.message!=='solver time limit')throw e;
    result.status='UNKNOWN';
  }finally{options.afterSolve?.();solver.delete();}
  result.elapsedMs=Date.now()-begin;
  return result;
}

export function packSquare(S,labels,fixed,library,options={}) {
  return packRectangles(S,labels.map(k=>[k,k,k+1]),fixed,library,options);
}

export function checkRectangles(S,inventory,tiles) {
  const dims=new Map(inventory.map(([id,u,v])=>[id,[Math.min(u,v),Math.max(u,v)]]));
  const labels=inventory.map(p=>p[0]);
  if (new Set(labels).size!==labels.length || tiles.length!==labels.length) return false;
  const seen=new Set(), rows=Array(S).fill(0n);
  for(const [k,x,y,w,h] of tiles) {
    if(!labels.includes(k)||seen.has(k)||![k,x,y,w,h].every(Number.isInteger)||w<=0||h<=0||
       Math.min(w,h)!==dims.get(k)[0]||Math.max(w,h)!==dims.get(k)[1]||x<0||y<0||x+w>S||y+h>S)return false;
    seen.add(k);const v=((1n<<BigInt(w))-1n)<<BigInt(x);
    for(let r=y;r<y+h;r++){if(rows[r]&v)return false;rows[r]|=v;}
  }
  return rows.every(r=>r===(1n<<BigInt(S))-1n);
}

export function checkPacking(S,labels,tiles) {
  return checkRectangles(S,labels.map(k=>[k,k,k+1]),tiles);
}
