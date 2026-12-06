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
function checkStars(rows,centers,poly,tri,weights) {
  const edges=poly.graphs.find(g=>g.key===poly.target).edges;
  const sum=x=>x.reduce((s,v)=>s+v,0n);
  const policy=(v,D,word)=>{
    const mask=word%1024,pivot=Math.floor(word/1024);
    if(!Number.isInteger(word)||word<0||word>=10240||(mask>>pivot&1))throw Error('selector');
    let t=v.map((n,i)=>mask>>i&1?n:0n);t[pivot]=D/2n-sum(t);
    if(2n*sum(t)!==D||t.some((n,i)=>n<0n||n>v[i]))throw Error('half');
    return t;
  };
  const result=[];
  for(const [key,cert] of Object.entries(rows)){
    const root=Number(key),center=centers.find(x=>x.root===root),D=BigInt(center.denominator);
    const vertex=tri.simplices[root].map(j=>poly.vertices[j].map(x=>BigInt(x)*D/BigInt(poly.scale)));
    const w=center.capacities.map(BigInt),beta=weights[root].weights.map(BigInt),total=sum(beta);
    if(D%BigInt(poly.scale)||beta.some(x=>x<=0n)||w.some((x,i)=>x*total!==sum(vertex.map((v,j)=>beta[j]*v[i]))))throw Error('center');
    let mass=0n;
    for(const [excluded,words] of Object.entries(cert)){
      const skip=Number(excluded);
      if(!Number.isInteger(skip)||skip<0||skip>=10||words.length!==10)throw Error('face');
      const points=vertex.filter((v,i)=>i!==skip).concat([w]);
      const h=points.map((v,i)=>policy(v,D,words[i]));
      for(let i=0;i<10;i++)for(let j=0;j<=i;j++){
        const cost=sum(edges.map(([u,v])=>h[i][u]*h[j][v]+h[i][v]*h[j][u]));
        if(25n*cost>D*D)throw Error('cross '+root+'/'+skip+'/'+i+'/'+j);
      }
      mass+=beta[skip];
    }
    result.push({root,certifiedCones:Object.keys(cert).map(Number),volumeNumerator:String(mass),volumeDenominator:String(total)});
  }
  return result;
}
const records=JSON.parse(readFileSync(new URL('stars.json',import.meta.url),'utf8'));
const results=checkStars(records.selectors,read('../verified.json'),read('../../polytope.json'),read('../../triangulation.json'),read('../../symmetry-947/certificate.json').witnesses);
assert.deepEqual(results,records.results);
console.log(JSON.stringify(results));
