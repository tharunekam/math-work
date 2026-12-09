'use strict'
// node verify-suffix-orders.js
const paired = [[1,"1",0,0],[2,"1",0,0],[3,"1",0,0],[4,"1",0,0],[5,"0000111",0,0],[6,"1",1,0],[7,"1",1,0],[8,"00001",0,0],[9,"1",1,0],[10,"00001",0,0],[11,"1",1,0],[12,"10000",1,0],[13,"10000",1,0],[14,"00001",3,0],[15,"1",3248,14415],[16,"1",47760,52399],[17,"00001",91156,65635],[18,"00001",91156,65635],[19,"00001",91156,65635],[20,"00001",91156,65635],[21,"00001",615444,65635],[22,"00001",1664020,65635],[23,"00001",1664020,65635],[24,"00001",5858324,65635],[25,"00001",14246932,65635],[26,"00001",31024148,65635]]
const binary = [[1,"01",0,0],[2,"1",0,0],[3,"1",0,0],[4,"1",0,0],[5,"1",0,0],[6,"1",2,0],[7,"1",2,0],[8,"1",3,0],[9,"1",2,0],[10,"1011101000110111001110",415,334],[11,"1011101000110111001110",415,334],[12,"1011101000110111001110",415,334],[13,"1011101000110111001110",2463,334],[14,"1011101000110111001110",6559,334],[15,"1011101000110111001110",6559,334]]
function excluded(rank,width) {
  let index=2, exponent=rank, nextShort=rank
  while (index<=2*width+1) {
    if (exponent===nextShort) { nextShort+=2**exponent; index++ }
    else index+=2
    exponent++
  }
  return exponent
}
function verify() {
  const rows=[]
  for (const [kind,samples] of [['paired',paired],['binary',binary]]) {
    for (const [width,word,initialA,initialB] of samples) {
      const mask=2**width-1, r=Number(kind==='binary'), order=2**(excluded(r,width)-r)
      const controls=Array.from(word, x=>r && x==='1' ? 2 : Number(x))
      // Symbols 0,1,2 give old western pair (0,0),(1,0),(0,1).
      let firstHalf
      for (let method=0;method<2;method++) {
        let a=initialA, b=initialB
        for (let n=1;n<=order;n++) {
          for (let j=0;j<controls.length;j++) {
            const wa=Number(controls[j]===1), wb=Number(controls[j]===2)
            if (method===0) {
              a=(a^(((a|b)<<1)|wa|wb))&mask
              b=(b^(a|(b<<1)|wb))&mask
            } else {
              const westA=(a<<1)|wa, westB=(b<<1)|wb
              b=(b^((a^westA)|westB))&mask
              a=(a^(westA|westB))&mask
            }
          }
          if (n===order/2) {
            if (a===initialA && b===initialB) throw Error('premature return')
            if (method===0) firstHalf=[a,b]
            else if (a!==firstHalf[0] || b!==firstHalf[1]) throw Error('half mismatch')
          }
        }
        if (a!==initialA || b!==initialB) throw Error('full return failed')
      }
      rows.push({width,kind,word,initialA,initialB,order,firstHalf})
    }
  }
  return rows
}
if (typeof module!=='undefined' && require.main===module) console.log(JSON.stringify(verify(),null,2))
