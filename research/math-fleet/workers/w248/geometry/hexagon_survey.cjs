function surveyHexagons(n) {
  if (!Number.isInteger(n) || n<2 || n>300) throw new Error("unsupported modulus");
  const mod=x=>(x%n+n)%n;
  function bez(a,b){let x=1,y=0,u=0,v=1;while(b){const q=Math.floor(a/b);[a,b]=[b,a-q*b];[x,u]=[u,x-q*u];[y,v]=[v,y-q*v];}return [a,x,y];}
  const nn=n*n;
  const rank=new Int32Array(nn), aa=[], cc=[], uu=[], vv=[];
  for(let a=0;a<n;a++)for(let c=0;c<n;c++){
    const [d,x,y]=bez(a,c),[g,z]=bez(d,n);if(g!==1)continue;
    rank[a*n+c]=aa.length+1;aa.push(a);cc.push(c);uu.push(mod(x*z));vv.push(mod(y*z));
  }
  const total=aa.length*n;
  function encode(a,b,c,d){const r=rank[mod(a)*n+mod(c)]-1;if(r<0)throw Error("nonunimodular");return r*n+mod(uu[r]*b+vv[r]*d);}
  function entries(id){const r=Math.floor(id/n),t=id-r*n,a=aa[r],c=cc[r];return [a,mod(a*t-vv[r]),c,mod(c*t+uu[r])];}
  const depth=new Uint8Array(total);depth.fill(255);
  const queue=new Uint32Array(total), root=encode(1,0,0,1);queue[0]=root;depth[root]=0;
  let head=0,tail=1,levels=[];
  function see(g,h){if(depth[g]===255){depth[g]=h;queue[tail++]=g;}}
  while(head<tail){const g=queue[head++],v=depth[g],t=g%n;
    levels[v]=(levels[v]??0)+1;
    const [a,b,c,d]=entries(g);see(t===n-1?g-t:g+1,v+1);see(t===0?g+n-1:g-1,v+1);
    see(encode(b,-a,d,-c),v+1);see(encode(-b,a,-d,c),v+1);
  }
  if(tail!==total)throw Error("incomplete signed BFS");
  const Fs=g=>{const [a,b,c,d]=entries(g);return encode(c,-d,a,-b);};
  const Ft=g=>{const [a,b,c,d]=entries(g);return encode(a-c,d-b,-c,d);};
  const visited=new Uint8Array(total), types={}, classSizes={}, observed=levels.map(()=>0);
  const forcedRotationPlateaus=[];let fixedS=0,fixedT=0,flatS=0,flatT=0;
  for(let g=0;g<total;g++){
    const sg=Fs(g),tg=Ft(g);
    if(Fs(sg)!==g||Ft(tg)!==g)throw Error("failed involution");
    if(Math.abs(depth[sg]-depth[g])>1||Math.abs(depth[tg]-depth[g])>1)throw Error("failed distance inequality");
    if(depth[sg]===depth[g])flatS++;
    if(depth[tg]===depth[g])flatT++;
    if(tg===g)fixedT++;
    if(sg===g){
      fixedS++;const [a,b,c,d]=entries(g);if(a!==c||d!==mod(-b)||mod(-2*a*b)!==1)throw Error("failed fixed equations");
      const roots=[g,encode(-c,-d,a,b),encode(-a,-b,-c,-d),encode(c,d,-a,-b)];
      if(roots.some(x=>depth[x]!==depth[g]))throw Error("incomplete signed rotation plateau");
      if(a<=n/2)forcedRotationPlateaus.push([a,depth[g]]);
    }
    if(visited[g])continue;
    let v=g;const all=[];
    for(let i=0;i<6;i++){all.push(v);v=i%2===0?Fs(v):Ft(v);}
    if(v!==g)throw Error("failed order three");
    const points=[...new Set(all)];
    if(points.length!==6&&points.length!==3)throw Error("unexpected orbit size");
    classSizes[points.length]=(classSizes[points.length]??0)+1;
    const lo=Math.min(...points.map(h=>depth[h])), row=[];
    for(let h of points){if(visited[h])throw Error("overlapping orbit");visited[h]=1;const height=depth[h];row[height-lo]=(row[height-lo]??0)+1;observed[height]++;}
    if(row.some((v,i)=>i>0&&i+1<row.length&&v*v<row[i-1]*row[i+1]))throw Error("failed local log concavity");
    const key=points.length+":"+row.join(",");
    if(!types[key])types[key]=levels.map(()=>0);
    types[key][lo]++;
  }
  if(observed.some((v,k)=>v!==levels[k]))throw Error("failed sphere reconstruction");
  let phi=0;for(let a=0;a<n;a++)if(bez(a,n)[0]===1)phi++;
  const expected=n%2?phi:0;
  if(fixedS!==expected||fixedT!==expected||(classSizes[3]??0)!==expected||classSizes[6]!== (total-3*expected)/6)throw Error("failed exact orbit count");
  if(forcedRotationPlateaus.length*2!==expected)throw Error("failed forced signed square count");
  if(n%2===0){const allowed=["6:1,2,2,1","6:1,3,2","6:2,3,1","6:3,3"];if(Object.keys(types).some(t=>!allowed.includes(t)))throw Error("unexpected even orbit shape");}
  return {n,group_order:total,diameter:levels.length-1,full_layers:levels,orbit_sizes:classSizes,fixedS,fixedT,flatS,flatT,forced_rotation_cycles_by_parameter_and_height:forcedRotationPlateaus,shifted_orbit_profiles:types};
}

if (require.main === module) {
  const levels = process.argv.slice(2).map(Number);
  if (!levels.length) throw new Error("provide at least one modulus");
  process.stdout.write(JSON.stringify(levels.map(surveyHexagons))+"\n");
}

module.exports = {surveyHexagons};
