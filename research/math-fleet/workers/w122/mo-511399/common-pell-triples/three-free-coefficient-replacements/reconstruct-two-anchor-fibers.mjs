import {writeFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';
import {joinPair,sources} from './verify.mjs';
import {genericCover} from '../../sadowski-special-fibers/verify_generic_norm_cover.mjs';

function projectedInputs(pool,limit){
 const moduli=[64,63,65,11,17,19,23,29,31,37,41,43,47,53,59,61,67],tables=moduli.map(m=>{const a=new Uint8Array(m);for(let i=0;i<m;i++)a[i*i%m]=1;return a;}),caches=moduli.map(()=>new Map()),kept=[];
 function square(n){let s=1n<<BigInt((n.toString(2).length+1)>>1);for(;;){const t=(s+n/s)>>1n;if(t>=s)return s*s===n;s=t;}}
 for(const [key,anchors] of pool){const C=key.split('/').map(Number),D=C.map(BigInt),found=new Set(anchors);
  const masks=moduli.map((m,i)=>{const a=C.map(x=>x%m).sort((u,v)=>u-v),k=(a[0]*m+a[1])*m+a[2],tab=caches[i];if(tab.has(k))return tab.get(k);const mask=new Uint8Array(m);for(let x=0;x<m;x++)mask[x]=tables[i][(1+x*a[0])*(1+x*a[1])%m*(1+x*a[2])%m];if(tab.size<4000)tab.set(k,mask);return mask;});
  const ok=x=>{const n=BigInt(x);return square((1n+D[0]*n)*(1n+D[1]*n)*(1n+D[2]*n));};
  for(const x of anchors)if(!ok(x))throw Error('invalid supplied anchor '+key);
  for(let r=1;r<=64;r++)if(masks[0][r%64])for(let x=r;x<=limit;x+=64){let i=1;while(i<moduli.length&&masks[i][x%moduli[i]])i++;if(i===moduli.length&&!found.has(x)&&ok(x))found.add(x);}
  if(found.size>=3)kept.push([key,[...found].sort((a,b)=>a-b)]);
 }return kept;
}

function anchorPairs(sources){const pairs=new Map();for(const seed of sources){const h=seed.heights.map(Number).filter(x=>x<20000000);for(let i=0;i<h.length;i++)for(let j=i+1;j<h.length;j++)pairs.set(h[i]+'/'+h[j],[h[i],h[j]]);}return [...pairs.values()];}

function fieldBlock(pairs,M,join){const out=[];for(const [h,k] of pairs){const models=new Set();join(h,k,M,(a,b,c)=>models.add([a,b,c].join('/')));out.push([h,k,[...models]]);}return out;}

function mergeAnchors(tables){const models=new Map();for(const [h,k,keys] of tables)for(const s of keys){if(!models.has(s))models.set(s,new Set());models.get(s).add(h);models.get(s).add(k);}return [...models].map(([key,a])=>[key,[...a]]);}

function auditFibers(records,selected){
 const keyed=new Map();for(const selections of selected)for(const [k,v] of selections){if(!keyed.has(k))keyed.set(k,new Set());for(const x of v)keyed.get(k).add(String(x));}
 const hist=[0,0,0,0,0,0],first=[0,0,0,0,0,0],fkeys=new Set(selected[0].map(r=>r[0]));let classes=0,marks=0;
 for(const row of records){const k=row.abc.join('/');if(!keyed.has(k))throw Error('extra model '+k);const exact=new Set(row.marks.map(([x])=>x));for(const x of keyed.get(k))if(!exact.has(x))throw Error('anchor missing '+k);keyed.delete(k);
  for(const [x,y] of row.marks){const z=BigInt(x),w=BigInt(y);if(z<=0n||w<=0n||w*w!==row.abc.reduce((u,c)=>u*(1n+BigInt(c)*z),1n))throw Error('ordinate '+k);}
  hist[row.marks.length]++;if(fkeys.has(k))first[row.marks.length]++;classes+=row.classes.length;marks+=row.marks.length;
 }
 if(keyed.size||records.length!==412||hist.join()!=='0,0,0,370,33,9'||first.join()!=='0,0,0,328,31,8'||marks!==1287||classes!==3090)throw Error('wrong unrestricted census');
 return {records:records.length,hist,first,classes,marks};
}

export function reconstructTwoAnchorFibers(){
 const primary=fieldBlock(anchorPairs(sources),250000,joinPair),auxiliary=fieldBlock([[1,6],[1,7],[2,11],[3,15],[4,8]],1000000,joinPair);
 const main=mergeAnchors(primary),extra=mergeAnchors(auxiliary);
 if(primary.length!==104||primary.reduce((n,r)=>n+r[2].length,0)!==16764||main.length!==16681)throw Error('primary coefficient census');
 const selected=[projectedInputs(main,100000),projectedInputs(extra,200000)];
 if(selected[0].length!==367||selected[1].length!==103)throw Error('finite positive projections');
 const keys=[...new Set(selected.flat().map(a=>a[0]))],records=keys.map(k=>genericCover(k.split('/').map(Number)));
 const summary=auditFibers(records,selected),additional=genericCover([10,791,64081]);
 if(JSON.stringify(additional.marks)!==JSON.stringify([['1','23628'],['8','512649'],['256320','2921640050879']]))throw Error('extra high input');
 return {summary,records,additional};
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const result=reconstructTwoAnchorFibers();
 if(process.argv[2])writeFileSync(process.argv[2],JSON.stringify(result)+'\n');
 console.log(JSON.stringify(result.summary));
}
