
const fs=require('node:fs'),assert=require('node:assert/strict'),read=name=>JSON.parse(fs.readFileSync(__dirname+'/'+name,'utf8'));
const {incomingSignatures,alternateSearch}=require('./reverse.js'),profiles=read('profiles.json'),expected=read('receipt.json');
for(const {hist,keep}of profiles){
 const types=[];for(let d=1;d<=5;d++)if(hist[d])types.push(...incomingSignatures(hist,d));
 const r=keep.map(s=>{const ans=alternateSearch(Array.from(s,c=>types[c.charCodeAt(0)-33]));assert.equal(ans.possible,false);return ans.nodes;});
 assert.deepEqual(r,expected.find(s=>s.hist.join()===hist.join()).per);
}console.log('All reverse-order orbit searches agree.');
