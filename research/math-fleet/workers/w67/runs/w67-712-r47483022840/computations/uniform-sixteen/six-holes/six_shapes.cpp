#include <algorithm>
#include <array>
#include <bit>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
using Shape = array<unsigned char,16>;
int main() {
    array<int,6> permutation{0,1,2,3,4,5};
    vector<array<unsigned char,64>> maps;
    do {
        array<unsigned char,64> map{};
        for(int m=1;m<64;m++) {
            int i=countr_zero(unsigned(m));
            map[m] = map[m^(1<<i)] | (1<<permutation[i]);
        }
        maps.push_back(map);
    } while(next_permutation(permutation.begin(),permutation.end()));
    set<Shape> unlabeled, labeled;
    int x;while(cin>>x) {
        Shape s{}; s[0]=x;
        for(int i=1;i<16;i++) {cin>>x;s[i]=x;}
        for(int a=0;a<16;a++) for(int b=0;b<a;b++) for(int c=0;c<b;c++) {
            if (s[a]&s[b]&s[c]) continue;
            auto next=s;next[a]|=32;next[b]|=32;next[c]|=32;
            sort(next.begin(),next.end());
            labeled.insert(next);
        }
    }
    cerr<<"Input extensions: "<<labeled.size()<<"\n";
    for(auto const& s:labeled) {
        auto canonical=s;
        for(auto const &map:maps) {
            Shape image; for(int i=0;i<16;i++) image[i]=map[s[i]];
            sort(image.begin(),image.end());
            if(image<canonical) canonical=image;
        }
        unlabeled.insert(canonical);
    }
    for(auto const &s:unlabeled) {
        for(int i=0;i<16;i++) cout<<int(s[i])<<(i==15?'\n':' ');
    }
    cerr<<"Six-hole shapes on sixteen vertices: "<<unlabeled.size()<<"\n";
    return unlabeled.size()!=4277;
}
