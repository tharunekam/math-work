function buildMarkedLP(row,shape){
 const [q,d,f,h,b,U,V,a,z]=row,[j,t,s,w,p,r,y,mu,mv]=shape,counts=[14-j-t+s-y,j-s-p,t-s-r,s-w,y,p,r,w],E=[],P=[],vars=[],caps=[],obj=[],A=[],B=[],labels=[];
 const M=[0,0,0,1,3,7,14,23,36,54,75,102,136,174,220,275,335,405],C=(n,k)=>k<0||k>n?0:k===0?1:k===1?n:k===2?n*(n-1)/2:n*(n-1)*(n-2)/6;
 const mult=T=>{let v=1;for(const x of new Set(T))v*=C(counts[x],T.filter(k=>k===x).length);return v;},add=(x,cap,goal)=>{const k=vars.length;vars.push(x);caps.push(cap);obj.push(goal);return k;};
 for(let i=0;i<8;i++)for(let j=i;j<8;j++){const cap=mult([i,j]);if(!cap)continue;let pair={i,j,cap,u:-1,v:-1};if(!(i&j&1))pair.u=add(['u',i,j],cap,0);if(!(i&j&2))pair.v=add(['v',i,j],cap,0);P.push(pair);
 for(let k=j;k<8;k++){const n=mult([i,j,k]);if(n)E.push({i,j,k,cap:n,id:add(['e',i,j,k],n,1)});}}
 function inequality(list,lim,label){const a=new Float64Array(vars.length);for(const [id,c] of list)if(id>=0)a[id]+=c;A.push(a);B.push(lim);labels.push(label);}
 for(let i=0;i<vars.length;i++)inequality([[i,1]],caps[i],'capacity '+i);for(const [side,max] of [['u',mu],['v',mv]])inequality(P.filter(e=>e[side]>=0).map(e=>[e[side],1]),max,'total missing '+side);
 for(const e of P)if((e.i&e.j&4)&&e.u>=0&&e.v>=0)inequality([[e.u,-1],[e.v,-1]],-e.cap,'old uv');
 for(const e of E){const g=[e.i,e.j,e.k],pairs=[[g[0],g[1],g[2]],[g[0],g[2],g[1]],[g[1],g[2],g[0]]];for(const [side,bit] of [['u',1],['v',2]]){if(g.filter(i=>i&bit).length>=2)continue;let co=[[e.id,1]],seen=new Set();for(const [a,b,k] of pairs){if(seen.has(a+8*b))continue;seen.add(a+8*b);const p=P.find(v=>v.i===a&&v.j===b);co.push([p[side],-(counts[k]-(a===k)-(b===k))]);}inequality(co,0,'triangle '+side);}}
 const types=counts.map((n,i)=>n?i:-1).filter(i=>i>=0);
 for(let mask=1;mask<1<<types.length;mask++){const selected=new Set(types.filter((_,i)=>mask>>i&1)),n=[...selected].reduce((s,i)=>s+counts[i],0),et=E.filter(e=>[e.i,e.j,e.k].every(x=>selected.has(x))).map(e=>[e.id,1]),pt=P.filter(p=>selected.has(p.i)&&selected.has(p.j)),x=[...selected].reduce((s,i)=>s+(i&4?counts[i]:0),0);
 for(let u=0;u<=1;u++)for(let v=0;v<=1;v++){const co=et.slice();let rem=u*v*x;for(const g of pt)for(const [enable,side] of [[u,'u'],[v,'v']])if(enable&&g[side]>=0){rem+=g.cap;co.push([g[side],-1]);}inequality(co,M[n+u+v]-rem,'deletion '+mask+'/'+u+'/'+v);}
 }
 const Cn=(n,k)=>{if(k<0||k>n)return 0;let result=1;for(let i=1;i<=k;i++)result=result*(n+1-i)/i;return result;};
 const P34=P.find(g=>g.i===3&&g.j===4),P44=P.find(g=>g.i===4&&g.j===4),E344=E.find(g=>g.i===3&&g.j===4&&g.k===4);if(P34&&P44&&E344){const k=counts[3],y=counts[4];inequality([[E344.id,1],[P34.u,1-y],[P34.v,1-y],[P44.u,-k],[P44.v,-k]],-k*P44.cap,'simultaneous links');}
 const taken=Array(8).fill(0);
 function boundSub(i,n){if(i<types.length){const t=types[i];for(let z=0;z<=counts[t];z++){taken[t]=z;boundSub(i+1,n+z);}return;}
 if(n<2||types.every(t=>!taken[t]||taken[t]===counts[t]))return;
 const mult=items=>{const used=Array(8).fill(0);for(const m of items)used[m]++;let w=1;for(const g of types)w*=Cn(counts[g]-used[g],taken[g]-used[g]);return w;},ways=mult([]),et=E.map(e=>[e.id,mult([e.i,e.j,e.k])]).filter(t=>t[1]),pt=P.map(p=>[p,mult([p.i,p.j])]).filter(t=>t[1]);const xx=types.reduce((s,g)=>s+(g&4?taken[g]:0),0);
 for(let u=0;u<=1;u++)for(let v=0;v<=1;v++){if(n+u+v<4)continue;let co=et.slice(),rem=u*v*xx*ways;for(const [g,weight] of pt)for(const [enable,side] of [[u,'u'],[v,'v']])if(enable&&g[side]>=0){rem+=g.cap*weight;co.push([g[side],-weight]);}inequality(co,M[n+u+v]*ways-rem,'sample '+taken.join('')+'/'+u+'/'+v);}
 }boundSub(0,0);
 return {A,b:B,c:obj,upper:caps,labels};
}
const fs=require('node:fs'),path=require('node:path');const read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),'utf8'));
const cuts=read('certificates.json'),live=read('remaining.json'),shapes=read('all-shapes.json'),expected=new Set(Object.entries(shapes).flatMap(([r,S])=>S.map(s=>r+'@'+s.join('/'))));
function claim(r,s){if(!expected.delete(r.join('/')+'@'+s.join('/')))throw Error('duplicate or unknown configuration');}
for(const [r,s,upper,den,cert] of cuts){claim(r,s);const m=buildMarkedLP(r,s),res=m.c.map(c=>BigInt(c*den));let n=0n;for(const [i,v] of cert){if(!Number.isInteger(v)||v<0||!m.A[i])throw Error('multiplier');n+=BigInt(m.b[i])*BigInt(v);for(let j=0;j<res.length;j++)res[j]-=BigInt(m.A[i][j])*BigInt(v);}for(let j=0;j<res.length;j++)if(res[j]>0n)n+=BigInt(m.upper[j])*res[j];if(n!==BigInt(upper)||n>=BigInt(r[1]*den))throw Error('dual');}
for(const [r,s] of live)claim(r,s);if(expected.size||cuts.length!==120||live.length!==9)throw Error('coverage');console.log(JSON.stringify({certificates:cuts.length,remaining:live.length}));
