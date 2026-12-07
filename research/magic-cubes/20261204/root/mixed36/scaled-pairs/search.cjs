function gcdNumber(a,b) { while (b) [a,b]=[b,a%b]; return a; }
function gcdBig(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a;}
function rootFloor(n,k){
  if(n<0n)throw Error("negative radicand");if(n<2n)return n;
  let x=1n<<BigInt(Math.ceil(n.toString(2).length/k)),K=BigInt(k);
  while(true){let y=((K-1n)*x+n/x**(K-1n))/K;if(y>=x)return x;x=y;}
}
function primeList(max){
 const flags=new Uint8Array(max+1),pr=[];for(let n=2;n<=max;n++)if(!flags[n]){pr.push(n);for(let k=n*n;k<=max;k+=n)flags[k]=1;}return pr;}


function dihedralStrips(U,T,gapFloor){
 const unique=new Map();let presentations=0,sameSign=0;const verify=[];
 for(let u=2;u<=U;u++)for(let v=1;v<u;v++){if(gcdNumber(u,v)!==1)continue;
  for(let x=0;x<=T;x++)for(let y=0;y<=T;y++){if(gcdNumber(x,y)!==1)continue;presentations++;
   const H=x*x+3*y*y,P=[2*x*x-6*y*y,-x*x-6*x*y+3*y*y,-x*x+6*x*y+3*y*y];
   const prs=[];for(const p of P){let b=u**4*H+u*v**3*p,a=v**4*H+u**3*v*p;if(!Number.isSafeInteger(b)||!Number.isSafeInteger(a))throw Error("large initial coefficients");
    if(b<0&&a<0)[a,b]=[-b,-a];if(a<=0||b<=a)continue;prs.push([a,b]);}
   if(prs.length<3)continue;sameSign++;prs.sort((a,b)=>a[0]-b[0]);
   const r=[...prs.map(q=>q[0]),...prs.map(q=>q[1])];if(new Set(r).size!==6)continue;const g=r.reduce(gcdNumber),s=r.map(t=>t/g);
   const diff=BigInt(s[3])**3n-BigInt(s[0])**3n;if(diff<=gapFloor)continue;
   const id=s.join(",");if(unique.has(id))continue;
   for(let j=1;j<3;j++)if(BigInt(s[j+3])**3n-BigInt(s[j])**3n!==diff)throw Error("polynomial identity failed");
   unique.set(id,s);if(verify.length<3)verify.push({u,v,x,y,s,delta:String(diff)});
  }
 }return {U,T,min_horizontal_gap_exclusive:String(gapFloor),presentations,sameSign,seeds:[...unique.values()],examples:verify};
}



function buildPools(B,multiple,depth){
 const classes=new Map(),ps=primeList(2*B);
 for(let y=1;y<=B;y++)for(let a=1-y;a<y;a++){if(!a||gcdNumber(Math.abs(a),y)!==1)continue;
  let d=y**3-a**3,scale=1;for(const p of ps){const c=p*p*p;if(c>d)break;while(d%c===0){d/=c;scale*=p;}}
  if(!classes.has(d))classes.set(d,[]);classes.get(d).push([BigInt(a),BigInt(y),BigInt(scale)]);
 }
 return buildGroups(classes,multiple,depth);
}
function buildGroups(classes,multiple,depth,triples=false){ const O=[1n,1n,0n];
 const pools=[],stats={gap_classes:classes.size,initial_points:0,nonempty_positive_curve_classes:0,positive_pairs:0,max_positive_per_class:0,max_digits:0};
 for(const [D,seeds] of classes){stats.initial_points+=seeds.length;const DB=BigInt(D);
  function norm(a){let g=a.reduce(gcdBig,0n);if(!g)throw Error("zero vector");if((a[2]||a[0])<0n)g=-g;return a.map(x=>x/g);}
  const neg=p=>!p[2]?O:[-p[1],-p[0],p[2]];
  const dot=(u,v,w)=>u[0]*v[0]*w[0]-u[1]*v[1]*w[1]+DB*u[2]*v[2]*w[2];
  function plus(u,v){if(!u[2])return v;if(!v[2])return u;let w;
   if(u.every((e,j)=>e===v[j])){if(u.includes(0n))return neg(u);const t=norm([-(u[1]**2n),-(u[0]**2n),0n]),A=dot(t,t,t),B=3n*dot(u,t,t);w=u.map((h,i)=>A*h-B*t[i]);}
   else{const A=dot(u,u,v),B=dot(u,v,v);w=u.map((h,i)=>B*h-A*v[i]);}return neg(norm(w));
  }
  const hits=new Map();function put(u){if(!u[2])return;if(u[0]<0n&&u[1]<0n)u=neg(u);if(u[0]<=0n||u[1]<=0n)return;
   if(dot(u,u,u)!==0n)throw Error("wrong cube gap");hits.set(u[0]+"/"+u[2],u);
  }
  const multis=seeds.map(P=>{const v=[O];for(let k=1;k<=multiple;k++){const p=plus(v[k-1],P);v.push(p);put(p);}return v;});
  for(let i=0;i<seeds.length;i++)for(let j=0;j<i;j++){for(let k=1;k<=depth;k++)for(let l=1;l<=depth;l++){put(plus(multis[i][k],multis[j][l]));put(plus(multis[i][k],neg(multis[j][l])));}}
  if(triples)for(let i=0;i<seeds.length;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++)for(const b of [seeds[j],neg(seeds[j])])for(const c of [seeds[k],neg(seeds[k])])put(plus(plus(seeds[i],b),c));
  const list=[...hits.values()];if(!list.length)continue;stats.nonempty_positive_curve_classes++;stats.max_positive_per_class=Math.max(stats.max_positive_per_class,list.length);stats.positive_pairs+=list.length;
  for(const p of list)for(const v of p)stats.max_digits=Math.max(stats.max_digits,v.toString().length);
  if(list.length>=2){pools.push({D,pts:list});pools.push({D:-D,pts:list.map(([x,y,q])=>[y,x,q])});}
 }
 return {pools,stats};
}

function specialGroups(strips){
 const classes=new Map();
 function push(u,v){let pairs=u.map((x,i)=>[BigInt(x),BigInt(v[i]),1n]);if(pairs[0][0]>pairs[0][1])pairs=pairs.map(([x,y,q])=>[y,x,q]);
  const d=pairs[0][1]**3n-pairs[0][0]**3n;if(!classes.has(d))classes.set(d,new Map());
  for(const p of pairs){if(p[1]**3n-p[0]**3n!==d)throw Error("mixed gap");classes.get(d).set(p.join(","),p);}
 }
 for(const s of strips){let [a,b,c,d,e,f]=s;push([a,b,c],[d,e,f]);push([a,d],[b,e]);push([a,d],[c,f]);push([b,e],[c,f]);}
 return new Map([...classes].map(([d,p])=>[d,[...p.values()]]));
}

function literatureGroups(){
 const classes=new Map(),data="9902523|100092 32051170;-6798 4919434;-22338 3656314;43672 10383069;-11988 4774114;126720 45380386\n24565833|-37656 9872932;86292 28167835;187270 81966083;-32058 10859260;-39798 9372019;236572 115719195\n1144421889|267748 588744383;1235988 1488490048;-333330 538877944;-648774 233133847;-422760 501863680;5104008 11545190143;-688974 19483912\n1683200989470|-88860785 81396479060;-87348261 204569627262;-63256830 674665720365;-40588401 800890328532;101707060 1326794024465;-35705670 814107128835;-44793980 786391914385;8308684440 757353550270065\n23381862574950|1826174700 78910161016275;794409100 25259021976275;-259483950 10918164759975;499986216 16176140969139;-503804925 2966885463150;798185799 25400836633032;165873591 11884516327764;215137494 12109307517153\n349043376293530|-734843410 173381106196815;5130038900 406775844709485;-2676929565 106184137901590;690947990 175464197227935;291207945620 157146639625792365;25120488440 3985280944128435;-872639080 172607374924365;2918890200 235215923409485;-102315705 174518619468760\n137006962414679910|-135797482140 46781315964225555;-150436201545 35891470127810220;-42200591214 67952721291406041;2327642247924 3551854243978575507;5504535148140 12914782107290941395;140506152430 86409469562070095;397507563420 259814927561209005;7162660587075 19169656506442936830;73148794740 71303068454026605;-102758626586 60063833881519937\n13293998056584952174157235|-30156002278649820 4093799681127459731025817;11364087102067560 6756491872572362690626342;-20835788771691894 5927660006237675713476241;1134264920569989390 1208031685828825118221478017;8907565209691176834 26585114133655761890666064910;111849199886121334 37992674604901443769570910;11724873521668020 6767159346634715672034457;-138658831412368575 12719819443574268333325811 2;165971060901522240 67941788876402816577138982;994768217796990 6647073075327662243966017;532896351059436225 576457310785324883248677823 4";
 for(const line of data.split("\n")){const [gap,coordinates]=line.split("|"),k=BigInt(gap),seeds=[];
  for(const pair of coordinates.split(";")){const [xn,yn,q=1n]=pair.split(" ").map(BigInt),x=4n*xn,y=8n*yn+(k%2n)*4n*q**3n,C=16n*k*k*q**6n;
   if(y*y!==x**3n+C)throw Error("bad source point on "+gap);
   const X=x**3n+4n*C,Y=y*(x**3n-8n*C),shift=36n*k*x**3n*q**3n;
   const p=[Y-shift,Y+shift,6n*x*X*q];let d=p.reduce(gcdBig,0n);if(p[2]<0n)d=-d;
   const [a,b,s]=p.map(v=>v/d);if(!s||b**3n-a**3n!==k*s**3n)throw Error("isogeny failure");
   seeds.push([a,b,s]);
  }classes.set(k,seeds);
 }return classes;
}

function alignPools(pools,shard=0,shards=1,crossOnly=false){
 const pr=[1000003,1000033];const modInv=(a,p)=>{let b=p,x=1,y=0;while(b){let q=Math.floor(a/b);[a,b]=[b,a-q*b];[x,y]=[y,x-q*y];}return (x%p+p)%p;};
 function unit(x,p){const P=BigInt(p);while(x%P===0n)x/=P;return Number(x%P);}
 function sig(x,q){return pr.map(p=>unit(x,p)*modInv(unit(q,p),p)%p);}
 const frac=(x,q)=>{const g=gcdBig(x,q);return [x/g,q/g];},key=(x,q)=>frac(x,q).join("/");
 function less(a,b){let l=a[0]*b[2],r=b[0]*a[2];return l<r?-1:l>r?1:0;}
 const stats={pools:pools.length,entries:0,ratio_presentations:0,modular_matches:0,exact_ratio_matches:0,distinct_aligned_pool_pairs:0,alignments_with_three:0,alignments_with_four:0,distinct_positive_witnesses:0,minimal_strip_control:false,max_matches:0,witnesses:[]};
 if(crossOnly){delete stats.ratio_presentations;stats.index_ratios=0;stats.query_ratios=0;}
 const compare=new Map(),all=new Set(),head=[],lst=[];for(let i=0;i<pools.length;i++){let pool=pools[i];if(pool.sigs){stats.entries+=pool.pts.length;continue;}pool.pts.sort(less);pool.xs=new Map(pool.pts.map((p,j)=>[key(p[0],p[2]),j]));pool.sigs=pool.pts.map(p=>sig(p[0],p[2]));pool.invs=pool.sigs.map(v=>v.map((h,j)=>modInv(h,pr[j])));stats.entries+=pool.pts.length;}
 function comparePairs(i,a,b,I,A,B){
  const l=pools[i],r=pools[I],u=l.pts[a],v=l.pts[b],U=r.pts[A],V=r.pts[B];stats.modular_matches++;
  if(u[0]*v[2]*V[0]*U[2]!==v[0]*u[2]*U[0]*V[2])return;
  let [c,d]=frac(u[0]*U[2],u[2]*U[0]);if(BigInt(l.D)*d**3n===BigInt(r.D)*c**3n)return;
  stats.exact_ratio_matches++;const id=i+","+I+","+c+"/"+d;if(all.has(id))return;all.add(id);stats.distinct_aligned_pool_pairs++;
  const hits=[];for(const [j,p] of l.pts.entries()){const j2=r.xs.get(key(p[0]*d,p[2]*c));if(j2!==undefined)hits.push([j,j2]);}
  if(hits.length<2)throw Error("missing original matched pair");
  if((Number(l.D)===721&&Number(r.D)===35929||Number(r.D)===721&&Number(l.D)===35929)&&c===d)stats.minimal_strip_control=true;
  stats.max_matches=Math.max(stats.max_matches,hits.length);if(hits.length<3)return;stats.alignments_with_three++;if(hits.length>3)stats.alignments_with_four++;
  for(let a=0;a<hits.length;a++)for(let b=0;b<a;b++)for(let e=0;e<b;e++){
   const g=[hits[a],hits[b],hits[e]].map(([j,k])=>{const x=l.pts[j],y=r.pts[k];return [frac(x[0],x[2]),frac(x[1],x[2]),frac(c*y[1],d*y[2])];});
   const q=g.flat().reduce((v,p)=>v*p[1]/gcdBig(v,p[1]),1n),z=g.map(row=>row.map(([n,t])=>n*(q/t)));
   if(new Set(z.flat()).size!==9)continue;
   for(let j=1;j<3;j++)for(let k=1;k<3;k++)if(z[j][k]**3n+z[0][0]**3n!==z[j][0]**3n+z[0][k]**3n)throw Error("invalid witness");
   const factor=z.flat().reduce(gcdBig,0n),w=z.map(row=>row.map(v=>String(v/factor)));stats.witnesses.push(w);stats.distinct_positive_witnesses++;
  }
 }
 for(let i=0;i<pools.length;i++){const L=pools[i];for(let a=0;a<L.pts.length;a++)for(let b=a+1;b<L.pts.length;b++){
  const lo=L.sigs[a],hi=L.invs[b];const k=(lo[0]*hi[0]%pr[0])*pr[1]+lo[1]*hi[1]%pr[1];if(k%shards!==shard)continue;let prior=compare.get(k);
  if(!crossOnly||!L.indexed)for(let j=prior;j!==undefined&&j!==-1;j=head[j])comparePairs(i,a,b,...lst[j]);
  if(!crossOnly||L.indexed){const j=lst.length;lst.push([i,a,b]);head.push(prior??-1);compare.set(k,j);}
  if(!crossOnly)stats.ratio_presentations++;else if(L.indexed)stats.index_ratios++;else stats.query_ratios++;
 }}return stats;
}

function directControl(){
 const {pools}=buildPools(36,4,2),sample=pools.filter((p,i)=>i%7===0||p.D===721||p.D===35929);
 const s=alignPools(sample),acc={pairs:0,best:0,triple:0,control:false};
 for(let i=0;i<sample.length;i++)for(let j=0;j<=i;j++){const l=sample[i],r=sample[j],scales=new Map();
  for(const p of l.pts)for(const q of r.pts){let a=p[0]*q[2],b=p[2]*q[0],g=gcdBig(a,b);a/=g;b/=g;
   if(BigInt(l.D)*b**3n===BigInt(r.D)*a**3n||i===j&&a>b)continue;
   const key=a+"/"+b;scales.set(key,(scales.get(key)||0)+1);}
  for(const [k,v] of scales){acc.best=Math.max(acc.best,v);if(v>=2){acc.pairs++;if((l.D===721&&r.D===35929||l.D===35929&&r.D===721)&&k==="1/1")acc.control=true;}if(v>=3)acc.triple++;}
 }
 const filtered={pairs:s.distinct_aligned_pool_pairs,best:s.max_matches,triple:s.alignments_with_three,control:s.minimal_strip_control};if(JSON.stringify(acc)!==JSON.stringify(filtered))throw Error("direct check disagrees");
 return {groups:sample.length,filtered,brute:acc};
}

module.exports={buildPools,buildGroups,specialGroups,literatureGroups,dihedralStrips,alignPools};
if(require.main===module){
const [mode]=process.argv.slice(2);
let result;
if(mode==="control")result=directControl();
else if(mode==="small150"||mode==="small250"){
 const [B,m,d]=mode==="small150"?[150,8,4]:[250,7,3];const {pools,stats}=buildPools(B,m,d);
 result={B,m,d,construct:stats,align:alignPools(pools)};
}else if(mode==="special"||mode==="published"){
 const isSpecial=mode==="special",S=isSpecial?24:32;
 const inputs=isSpecial?specialGroups(dihedralStrips(24,21,10n**15n).seeds):literatureGroups();
 const {pools,stats}=buildGroups(inputs,isSpecial?6:7,3,!isSpecial);
 const receipts=[];for(let j=0;j<S;j++)receipts.push(alignPools(pools,j,S));result={stats,receipts};
}else throw Error("Choose control, small150, small250, special, or published.");
console.log(JSON.stringify(result,null,2));
}
