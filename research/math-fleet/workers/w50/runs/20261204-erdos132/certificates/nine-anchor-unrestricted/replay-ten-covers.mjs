import {readFileSync,readdirSync} from "node:fs";
import {join,dirname} from "node:path";
import {fileURLToPath} from "node:url";
import {isDeepStrictEqual as same} from "node:util";
function census(c){const T=BigInt(c.betaTrace),C=BigInt(c.betaConstant),m=BigInt(c.distanceMultiplier),g=c.metric.map(x=>x.map(BigInt)),K=(a,b)=>[a[0]*b[0]+C*a[1]*b[1],a[0]*b[1]+a[1]*b[0]+T*a[1]*b[1]],k=c.lens.length;
const lenkeys=c.lens.map(x=>x.join(",")),ids=new Map(lenkeys.map((x,i)=>[x,i])),P=c.old.concat(c.profiles.map(r=>r.p)).map(v=>v.map(BigInt)),n=P.length,D=P.map(()=>[]);
function length(a,b){let u=P[a].map((x,i)=>x-P[b][i]),v=u.slice(2),l=K(g[0],K(u,u)),s=K(g[1],K(u,v)),r=K(g[2],K(v,v)),q=[m*(l[0]+2n*s[0]+r[0]),m*(l[1]+2n*s[1]+r[1])].join(",");if(!ids.has(q))ids.set(q,ids.size);return ids.get(q)}
for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)D[i][j]=length(i,j);
let core=Array(k).fill(0);for(let i=0;i<9;i++)for(let j=i+1;j<9;j++){if(D[i][j]>=k)throw Error("uncoded base pair");core[D[i][j]]++}
let base=Array(n);for(let i=9;i<n;i++){base[i]=[];for(let j=0;j<9;j++)base[i].push(D[j][i]);}
let active=0,valid=0,hist={},extremal=[],rarest=10,byPalette={},seenLabels={},tenCertificates=[],exchanges={};const triples=[];for(let x=0;x<13;x++)for(let y=x+1;y<13;y++)for(let z=y+1;z<13;z++)triples.push({mask:(1<<x)|(1<<y)|(1<<z),old:[x,y,z].filter(i=>i<9).length});triples.sort((a,b)=>a.old-b.old||a.mask-b.mask);const num=new Uint8Array(1<<15);for(let z=1;z<num.length;z++)num[z]=1+num[z&(z-1)];
for(let a=9;a<n;a++)for(let b=a+1;b<n;b++)for(let e=b+1;e<n;e++)for(let f=e+1;f<n;f++){active++; let rows=[a,b,e,f],cnt=new Map(core.map((x,i)=>[i,x]));let add=(v)=>cnt.set(v,1+(cnt.get(v)||0));
for(let i=0;i<4;i++){for(let x of base[rows[i]])add(x);for(let j=0;j<i;j++)add(D[rows[j]][rows[i]]);if(cnt.size>7)break}
if(cnt.size>7)continue;let C=[...cnt.values()].sort((a,b)=>b-a);if(C.reduce((a,b)=>a+b,0)!==78)throw Error("incomplete");let R=C.filter(v=>v<=13).length;let chosen=[0,1,2,3,4,5,6,7,8,...rows],ans;for(let {mask,old} of triples){let word=0;for(let i=0;i<13&&num[word]<=6;i++)if(!(mask&(1<<i)))for(let j=i+1;j<13;j++)if(!(mask&(1<<j)))word|=1<<D[chosen[i]][chosen[j]];if(num[word]<=6){ans=[mask,word,old];break;}}if(!ans)throw Error("no ten-core "+c.id);let [exclude,use,ol]=ans;let [aa,bb,hh,ll]=rows.map(x=>x-9),pos=aa+bb*(bb-1)/2+hh*(hh-1)*(hh-2)/6+ll*(ll-1)*(ll-2)*(ll-3)/24;tenCertificates.push([pos,exclude,use]);exchanges[ol]=(exchanges[ol]||0)+1;valid++;rarest=Math.min(rarest,R);hist[R]=(hist[R]||0)+1;byPalette[cnt.size]=(byPalette[cnt.size]||0)+1;let key=C.join(",");seenLabels[key]=(seenLabels[key]||0)+1;if(R<=3)extremal.push([a-9,b-9,e-9,f-9,R,C]);}
return {id:c.id,active,valid,exchanges,tenCertificates};}

const folder=dirname(fileURLToPath(import.meta.url));
const input=(re)=>readdirSync(folder).filter(x=>re.test(x)).sort().flatMap(name=>readFileSync(join(folder,name),"utf8").trim().split("\n").map(JSON.parse));
const models=input(/^lower-charts-\d\d\.jsonl$/).map(x=>x.chart);
const archived=input(/^ten-covers-\d\d\.jsonl$/);
if(models.length!==470||archived.length!==470)throw Error("missing chart");
const aggregate={};
for(let j=0;j<models.length;j++){
 const actual=census(models[j]);
 if(!same(actual,archived[j]))throw Error("typed cover certificate disagrees for "+models[j].id);
 for(const [k,v] of Object.entries(actual.exchanges))aggregate[k]=(aggregate[k]||0)+v;
}
if(!same(aggregate,{"0":41066,"1":1316,"2":382,"3":47}))throw Error("whole census mismatch");
console.log(JSON.stringify({status:"PASS",cores:470,every_compatible_quartet_has_ten_site_six_length_subset:42811,minimum_old_sites_replaced:aggregate},null,2))
