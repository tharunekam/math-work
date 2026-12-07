export function optimizePacking(side, seed, missing, options) {
  let state = options.seed >>> 0;
  const random = () => { state = (Math.imul(1664525, state) + 1013904223) >>> 0; return state / 4294967296; };
  const rows = seed.map(t => t.slice());
  for (const k of missing) rows.push([k, Math.floor(random()*(side-k)), Math.floor(random()*(side-k)), k, k+1]);
  if (rows.reduce((a,t)=>a+t[3]*t[4],0) !== side*side) throw Error('inventory area');
  const n=rows.length, L=side+2, diff=new Int32Array(L*L), integral=new Int32Array(L*L), weights=new Uint16Array(n*n);
  weights.fill(1);
  function overlap(a,b) { return Math.max(0,Math.min(a[1]+a[3],b[1]+b[3])-Math.max(a[1],b[1]))*Math.max(0,Math.min(a[2]+a[4],b[2]+b[4])-Math.max(a[2],b[2])); }
  function loss(){let v=0;for(let i=0;i<n;i++)for(let j=0;j<i;j++)v+=overlap(rows[i],rows[j]);return v;}
  let bestValue=loss(), best=rows.map(t=>t.slice()), stale=0, moves=0, records=[[0,bestValue]];
  const visits=new Uint16Array(n);
  for(;moves<options.iterations && bestValue;moves++) {
    const candidates=[], pairs=[]; let total=0;
    for(let i=0;i<n;i++){let cost=0; for(let j=0;j<n;j++)if(i!==j){let v=overlap(rows[i],rows[j]);if(v){cost+=v*weights[i*n+j];if(j<i)pairs.push([i,j,v]);}}
      const score=cost?1+Math.sqrt(cost):0;total+=score;candidates.push(score);}
    let index=n-1;
    if(moves===0 && missing.length) index=seed.length;
    else if(stale>7 && random()<.23) index=Math.floor(random()*n);
    else {let r=random()*total;for(let i=0;i<n;i++){r-=candidates[i];if(r<0){index=i;break;}}}
    const current=rows[index], k=current[0];visits[index]++;
    diff.fill(0); integral.fill(0);
    for(let j=0;j<n;j++)if(j!==index){const t=rows[j],x=t[1],y=t[2],X=x+t[3],Y=y+t[4],v=weights[index*n+j];diff[y*L+x]+=v;diff[y*L+X]-=v;diff[Y*L+x]-=v;diff[Y*L+X]+=v;}
    for(let y=0;y<side;y++){let cover=0,rowSum=0;const at=y*L,next=(y+1)*L;for(let x=0;x<side;x++){if(y)diff[at+x]+=diff[at+x-L];cover+=diff[at+x];rowSum+=cover;integral[next+x+1]=integral[at+x+1]+rowSum;}}
    const cols=new Int32Array(side), lines=new Int32Array(side);
    for(let j=0;j<n;j++)if(j!==index){const [,sx,sy,sw,sh]=rows[j];for(let x=sx;x<sx+sw;x++)cols[x]+=sh;for(let y=sy;y<sy+sh;y++)lines[y]+=sw;}
    const kick=stale>30 && random()<.22; const jitter=kick?(1+Math.floor(Math.min(side,stale/12)))*Math.sqrt(Math.max(1,bestValue/n)):0;
    let selected=current, low=Infinity, tie=0;
    for(let turn=0;turn<2;turn++){const w=k+turn,h=k+1-turn;
      const axis=(j,size)=>{const v=new Set([0,side-size]);for(let z=0;z<n;z++)if(z!==index){const a=rows[z][j],b=a+rows[z][j+2];for(const p of [a-size,b-size,a,b])if(p>=0&&p<=side-size)v.add(p);}return [...v];};
      const xx=axis(1,w), yy=axis(2,h);
      const px=new Int32Array(side+1), py=new Int32Array(side+1);
      for(let z=0;z<side;z++){px[z+1]=px[z]+Math.abs(cols[z]+h-side)-Math.abs(cols[z]-side);py[z+1]=py[z]+Math.abs(lines[z]+w-side)-Math.abs(lines[z]-side);}
      const reweight=stale>45?1+Math.floor(stale/80)%4:1;
      for(const y of yy){const base=y*L,end=(y+h)*L;for(const x of xx){const actual=integral[end+x+w]-integral[end+x]-integral[base+x+w]+integral[base+x];const score=actual+options.lineWeight*reweight*((px[x+w]-px[x])+(py[y+h]-py[y]))+(jitter?jitter*random():0);
        if(score<low){low=score;tie=1;selected=[k,x,y,w,h];}else if(score===low&&random()<1/(++tie))selected=[k,x,y,w,h];
      }}
    }
    if(options.audit && !jitter){const weighted=rows.reduce((a,b,j)=>a+(j===index?0:weights[index*n+j]*overlap(selected,b)),0);const [,x,y,w,h]=selected;let dl=0;for(let u=x;u<x+w;u++)dl+=Math.abs(cols[u]+h-side)-Math.abs(cols[u]-side);for(let v=y;v<y+h;v++)dl+=Math.abs(lines[v]+w-side)-Math.abs(lines[v]-side);const mult=stale>45?1+Math.floor(stale/80)%4:1;const expected=weighted+options.lineWeight*mult*dl;if(low!==expected)throw Error('weighted integral and line differences '+low+' '+expected);} rows[index]=selected;const value=loss();if(value<bestValue){bestValue=value;best=rows.map(t=>t.slice());records.push([moves+1,value]);stale=0;}else stale++;
    if(stale%8===7 && pairs.length){const q=pairs.map(([a,b,v])=>[v/(1+weights[a*n+b]),a,b]).sort((a,b)=>b[0]-a[0]);for(let i=0;i<Math.min(2,q.length);i++){const [,a,b]=q[i];if(weights[a*n+b]<4095)weights[a*n+b]=++weights[b*n+a];}}
    if(stale>180 && random()<.015){for(let i=0;i<n;i++)rows[i]=best[i].slice();for(let j=0;j<weights.length;j++)weights[j]=Math.max(1,(weights[j]+1)>>1);stale=0;}
  }
  return {side,iterations:moves,loss:bestValue,tiles:best,records,visits:[...visits]};
}
