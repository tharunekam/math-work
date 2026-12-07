import {published,skeleton,binarySpace} from './skeleton.mjs';

function dot(a,b){let h=a&b,x=0;while(h){x^=1;h&=h-1n;}return x;}

function solve(eqs,n) {
 const piv=new Map,one=1n<<BigInt(n),mask=one-1n;
 for(let x of eqs){for(let j=n-1;j>=0;j--)if(x>>BigInt(j)&1n){if(piv.has(j))x^=piv.get(j);else{piv.set(j,x);break;}}if(x===one)return null;}
 function back(seed,particular){let v=seed;for(let j=0;j<n;j++)if(piv.has(j)){const z=piv.get(j);if(dot(z&mask,v)^(particular&&!!(z&one)?1:0))v|=1n<<BigInt(j);}return v;}
 return{rank:piv.size,particular:back(0n,true),basis:Array.from({length:n},(_,i)=>i).filter(i=>!piv.has(i)).map(i=>back(1n<<BigInt(i),false))};
}

function actualLift(s){
 const n=s.d+47,eq=[[],[]],label=[],G=[0,5,10,15];
 function act(g,x){const y=x%20;return x-y+10*((Math.floor(g/10)+Math.floor(y/10))%2)+(g%10+y%10)%10;}
 for(const E of s.fibres){const x=Math.min(...E);G.forEach((g,i)=>{label[act(g,x)]=i;});}
 for(const [r,row] of s.rows.entries())for(const x of row.blocks[0].filter(x=>x<60)){const e=s.edgeOf[x],v=s.coeff[r][e]|1n<<BigInt(s.d+r)|1n<<BigInt(s.d+32+e);
 for(let i=0;i<2;i++)eq[i].push(v|BigInt(label[x]>>i&1)<<BigInt(n));}
 return eq.map(v=>{const ans=solve(v,n);if(!ans)throw Error('published lift is inconsistent');return ans.particular&((1n<<BigInt(s.d))-1n);});
}

function complements(s,x){const one=1n<<BigInt(s.d),eq=[];
 for(const [a,b] of s.forms){const i=dot(a,x),j=dot(b,x);if(!i&&!j)return null;eq.push(one^(j?a:0n)^(i?b:0n));}
 return solve(eq,s.d);
}

function graphAction(s,g){const n=s.d+47,piv=new Map;
 for(const [r,e] of s.V){const rr=g.r[r],ee=g.e[e];let a=s.coeff[rr][ee]|1n<<BigInt(s.d+rr)|1n<<BigInt(s.d+32+ee),b=s.coeff[r][e];
 for(let i=n-1;i>=0;i--)if(a>>BigInt(i)&1n){if(!piv.has(i)){piv.set(i,[a,b]);break;}const [v,w]=piv.get(i);a^=v;b^=w;}if(!a&&b)throw Error('inconsistent action');}
 const images=[];for(let i=0;i<n;i++){let y=0n;if(piv.has(i)){const [a,b]=piv.get(i);y=b;for(let t=0;t<i;t++)if(a>>BigInt(t)&1n)y^=images[t];}images.push(y);}
 return images.slice(0,s.d);
}

function orderOf(p){let z=p.map((_,i)=>i),n=0;do{z=z.map(v=>p[v]);n++;}while(z.some((v,i)=>i!==v));return n;}

function compose(forms,T){return forms.map(v=>T.reduce((a,w,i)=>v>>BigInt(i)&1n?a^w:a,0n));}

function liftBlocks(s,x,y){
 const blocks=s.edges.map((e,i)=>[60+(+e[0]),60+(+e[1]),...Array.from({length:4},(_,j)=>4*i+j)]);
 for(const [r,row] of s.rows.entries())for(let g=0;g<4;g++){const b=row.f<0?[]:[row.f];for(const e of row.edges)b.push(4*e+(g^(dot(s.coeff[r][e],x)+2*dot(s.coeff[r][e],y))));blocks.push(b);}
 const pairs=new Set;for(const b of blocks)for(let i=0;i<6;i++)for(let j=0;j<i;j++){const h=66*Math.max(b[i],b[j])+Math.min(b[i],b[j]);if(pairs.has(h))throw Error('lift repeated point pair');pairs.add(h);}if(blocks.length!==143||pairs.size!==2145)throw Error('bad lift');return blocks;
}

function connectedLifts(s,X,Y){const pending=[X,Y,X^Y],points=new Set,lines=new Map,dimensions={};for(let j=0;j<pending.length;j++){const x=pending[j];if(points.has(x))continue;points.add(x);const r=complements(s,x);if(!r)throw Error('missing pencil');const n=r.basis.length;dimensions[n]=(dimensions[n]||0)+1;let ys=[r.particular];for(const b of r.basis)ys.push(...ys.map(t=>t^b));for(const y of ys){const v=[x,y,x^y].sort((a,b)=>a<b?-1:a>b?1:0),k=v.join('/');if(lines.has(k))continue;lines.set(k,v);for(const t of v)if(!points.has(t))pending.push(t);}}
 for(const [x,y] of lines.values())liftBlocks(s,x,y);return {points:points.size,dimensions,lines:[...lines.values()]};
}

function balancedVectors(forms,basis) {
 const n=basis.length,restrict=h=>basis.reduce((u,b,i)=>u|BigInt(dot(h,b))<<BigInt(i),0n),pool=[];
 const seen=new Set;for(const [a,b] of forms){const u=restrict(a),v=restrict(b),tag=[u,v,u^v].sort((x,y)=>x<y?-1:x>y?1:0).join('/');if(!seen.has(tag)){seen.add(tag);pool.push([u,v]);}}
 const piv=new Map,coords=[];function reduce(h){let z=0n;for(let i=n-1;i>=0;i--)if(h>>BigInt(i)&1n&&piv.has(i)){const [x,y]=piv.get(i);h^=x;z^=y;}return[h,z];}
 function insert(q){const [h,z]=reduce(q);if(!h)return false;const j=h.toString(2).length-1;piv.set(j,[h,z^1n<<BigInt(coords.length)]);coords.push(q);return true;}
 let pairs=0;const other=[];for(const [a,b] of pool){const [u]=reduce(a),[v]=reduce(b);if(!u||!v||u===v){other.push([a,b]);continue;}insert(a);insert(b);pairs++;}
 for(let j=0;j<n;j++)insert(1n<<BigInt(j));if(coords.length!==n)throw Error('coordinate basis');
 const toOld=Array.from({length:n},(_,i)=>reduce(1n<<BigInt(i))[1]),residual=other.map(([a,b])=>[reduce(a)[1],reduce(b)[1]]);
 const cut=2*Math.floor(pairs/2),lowMask=(1n<<BigInt(cut))-1n;
 function assignments(start,end){let result=[0];for(let k=start;k<end;){const sex=k<2*pairs,nxt=[];for(const z of result){if(sex)for(const v of [1,2,3])nxt.push(z+v*2**(k-start));else nxt.push(z,z+2**(k-start));}result=nxt;k+=sex?2:1;}return result;}
 const left=assignments(0,cut),right=assignments(cut,n),words=Math.ceil(right.length/32),par=new Uint8Array(65536);for(let i=1;i<65536;i++)par[i]=par[i>>>1]^(i&1);
 const bit=x=>par[x&65535]^par[x>>>16],columns=[];
 for(const [a,b] of residual){const aL=Number(a&lowMask),bL=Number(b&lowMask),aR=Number(a>>BigInt(cut)),bR=Number(b>>BigInt(cut)),mask=Array.from({length:4},()=>new Uint32Array(words));
 for(let r=0;r<right.length;r++){const z=right[r],t=bit(z&aR)+2*bit(z&bR);mask[t][r>>>5]|=1<<(r&31);}
 columns.push({aL,bL,mask});}
 const result=[],available=new Uint32Array(words);
 for(const L of left){available.fill(0xffffffff);if(right.length%32)available[words-1]=(2**(right.length%32)-1)>>>0;
 for(const {aL,bL,mask} of columns){const bad=mask[bit(L&aL)+2*bit(L&bL)];for(let k=0;k<words;k++)available[k]&=~bad[k];}
 for(let w=0;w<words;w++){let q=available[w];while(q){const t=q&-q;q^=t;const j=32*w+31-Math.clz32(t),h=BigInt(L)|(BigInt(right[j])<<BigInt(cut));
 const X=toOld.reduce((v,p,i)=>dot(p,h)?v^basis[i]:v,0n);result.push(X);}}}
 return {n,pairs,conditions:pool.length,dimensions:[left.length,right.length],vectors:result};
}

function invariantLifts(s,T,ord,eligible){
 const f=T.map((r,i)=>r^1n<<BigInt(i)),one=1n<<BigInt(s.d),lines=new Map;let count=0;
 for(const x of eligible){const eq=s.forms.map(([a,b])=>one^(dot(a,x)?b:0n)^(dot(b,x)?a:0n));
 for(const t of ord%2?[0]:[0,1]){const v=solve(eq.concat(f.map((a,i)=>a|((t&&x>>BigInt(i)&1n)?one:0n))),s.d);if(!v)continue;
 let ys=[v.particular];for(const h of v.basis)ys.push(...ys.map(y=>h^y));for(const y of ys){const line=[x,y,x^y].sort((a,b)=>a<b?-1:a>b?1:0);lines.set(line.join('/'),{line,t});}count++;}}
 return {count,lines:[...lines.values()]};}

export {dot,solve,actualLift,complements,graphAction,orderOf,compose,liftBlocks,connectedLifts,balancedVectors,invariantLifts};
if(import.meta.url===new URL(process.argv[1],'file:').href){
 const model=binarySpace(skeleton(published().blocks));
 const [x,y]=actualLift(model),component=connectedLifts(model,x,y);
 if(component.lines.length!==4||component.points!==8)throw Error('component');
 console.log(JSON.stringify({componentLines:component.lines.length,componentPoints:component.points,kernelDimensions:component.dimensions}));
 for (const o of [3,4,5,6]){
  const g=model.perms.find(s=>orderOf(s.v)===o),T=graphAction(model,g),fixed=solve(T.map((r,i)=>r^(1n<<BigInt(i))),model.d).basis;
  const z=balancedVectors(model.forms,fixed),all=invariantLifts(model,T,o,z.vectors);
  for(const {line} of all.lines)liftBlocks(model,line[0],line[1]);
  console.log(JSON.stringify({order:o,fixedDimension:fixed.length,balances:z.conditions,balanced:z.vectors.length,identityOrInvolutoryAction:all.lines.length}));
 }
}
