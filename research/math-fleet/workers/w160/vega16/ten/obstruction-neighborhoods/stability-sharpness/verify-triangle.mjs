import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import assert from 'node:assert/strict';

const pins={
  '../verified.json': ['af17ddd2f71d9b19d2ffb2551d54e3a3dfe26591','05246cf359e05361e83038733a059ad99ab2c9c88e89dc3226d04d17323ae122',23822],
  '../../polytope.json': ['147a8b576d5cbc480925b2a558ae83a712ed0213','fe074cc9127f6228ad9d0ebc68a1d7328a1c0e4318b4e79c98a8ebc90da16d07',2972],
  '../../triangulation.json': ['6d0564e4551d907108e911253a353e72c5e126cd','b7d693f549af159b46e2eb4ae6bacf15313b8cc4a99ef73f549b92baa0e8f149',29189],
  '../../symmetry-947/certificate.json': ['cba5446b6e445ae3c72ac09f8dabbfb2d885b7d7','656e0fcc8693a429c266b1fd5cbcd4ebda6b64e285ca610ca8dee5a2eeaadb0d',23904]
};
function read(path){
  const buf=readFileSync(new URL(path,import.meta.url));
  const [git,sha,n]=pins[path];
  assert.equal(buf.length,n);
  assert.equal(createHash('sha256').update(buf).digest('hex'),sha);
  assert.equal(createHash('sha1').update('blob '+n+'\0').update(buf).digest('hex'),git);
  return JSON.parse(buf);
}
function triangleRays(centers,poly,tri,old){
 const E=poly.graphs.find(g=>g.key===poly.target).edges,adj=Array.from({length:10},()=>new Set());
 for(const [v,w]of E){if(v===w||adj[v].has(w))throw Error('simple graph');adj[v].add(w);adj[w].add(v)}
 for(let v=0;v<10;v++)for(let w of adj[v])for(let x of adj[v])if(adj[w].has(x))throw Error('triangle');
 const grid=1048576n,frac=(x,y)=>{let a=x,b=y;while(b){let r=a%b;a=b;b=r}return [String(x/a),String(y/a)]};
 return centers.map((c,i)=>{const D=BigInt(c.denominator),H=D*grid;
 if(H%4n||D%BigInt(poly.scale))throw Error('scale');const w=c.capacities.map(BigInt),h=c.half.map(BigInt);
 const e=E.reduce((s,[v,w])=>s+2n*h[v]*h[w],0n),B=h.map((_,v)=>[...adj[v]].reduce((s,j)=>s+h[j],0n)).reduce((a,b)=>a>b?a:b);
 const den=25n*D*D,num=D*D-25n*e;if(num<=0n)throw Error('positive margin');
 const rayNumerators=tri.simplices[c.root].map((k,j)=>{const p=poly.vertices[k].map(x=>BigInt(x)*D/BigInt(poly.scale));
   function good(g){const loss=h.reduce((s,x,a)=>{let y=grid*x-(grid-g)*w[a]-g*p[a];return s+(y>0n?y:0n)},0n);
    const u=loss<H/4n?loss:H/4n,twiceGraph=2n*u*(H-2n*u),twiceWitness=4n*B*grid*loss+loss*loss;
    return 25n*(2n*e*grid*grid+(twiceGraph<twiceWitness?twiceGraph:twiceWitness))<=2n*H*H;}
   let l=0n,r=grid+1n;while(r-l>1n){let mid=(r+l)/2n;if(good(mid))l=mid;else r=mid}
   if(!good(l)||l<grid&&good(l+1n)||l<=BigInt(old[i].rayNumerators[j]))throw Error('exact comparison');
   return Number(l);
 });
 return {root:c.root,denominator:Number(grid),rayNumerators,rationalL1Radius:frac(2n*num*(den+2n*num),den*den)};
 });
}
const generic=JSON.parse(readFileSync(new URL("rays.json",import.meta.url)));
const actual=triangleRays(read('../verified.json'),read('../../polytope.json'),read('../../triangulation.json'),generic);
assert.deepEqual(actual,JSON.parse(readFileSync(new URL('triangle-rays.json',import.meta.url))));
const deltas=actual.flatMap((r,i)=>r.rayNumerators.map((v,j)=>v-generic[i].rayNumerators[j]));
console.log(JSON.stringify({centers:actual.length,rays:deltas.length,minimumAdditionalGridSteps:Math.min(...deltas),maximumAdditionalGridSteps:Math.max(...deltas)}));
