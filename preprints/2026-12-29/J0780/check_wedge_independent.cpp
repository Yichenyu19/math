// Independent cross-check: use all 6! wedge summands and divide by (2!)^3.
// Unlike check_order_types.js, this does not enumerate increasing-pair partitions.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <vector>
using Perm=std::array<int,6>;
static int sgn(const Perm &p){
  int parity=0;
  for(int i=0;i<6;i++)for(int j=i+1;j<6;j++) parity^=(p[i]>p[j]);
  return parity?-1:1;
}
int main(){
  std::vector<Perm> perms;
  Perm p{1,2,3,4,5,6};
  do {perms.push_back(p);}while(std::next_permutation(p.begin(),p.end()));
  assert(perms.size()==720);
  std::vector<std::array<int,720>> left(720),right(720);
  for(int i=0;i<720;i++){
    std::array<int,7> rank{};
    for(int j=0;j<6;j++)rank[perms[i][j]]=j;
    auto eps=[&](int a,int b){return rank[a]<rank[b]?1:-1;};
    for(int j=0;j<720;j++){
      const Perm &q=perms[j];
      left[i][j]=sgn(q)*(q[0]<q[1]?1:-1)*eps(q[2],q[3]);
      right[i][j]=eps(q[4],q[5]);
    }
  }
  std::map<int,int> freq;
  int cnt=0,maxima=0;
  for(int a=0;a<720;a++)for(int b=0;b<720;b++){
    int numerator=0;
    for(int j=0;j<720;j++) numerator+=left[a][j]*right[b][j];
    assert(numerator%8==0);
    const int W=numerator/8,absW=W<0?-W:W;
    ++freq[absW];++cnt;
    if(absW==22){
      ++maxima;
      for(int k:perms[a])std::cout<<k;
      std::cout<<" ";
      for(int k:perms[b])std::cout<<k;
      std::cout<<" "<<W<<"\n";
    }
  }
  const std::map<int,int> expected{{2,329656},{6,142356},{10,37212},
    {14,8148},{18,1020},{22,8}};
  assert(freq==expected&&cnt==518400&&maxima==8);
  for(auto [w,n]:freq)std::cout<<w<<": "<<n<<"\n";
  std::cout<<"order pairs: "<<cnt<<"\nPASS\n";
}
