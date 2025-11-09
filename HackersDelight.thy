theory HackersDelight
  imports "HOL-Library.Word" "HOL.Bit_Operations"
begin
context
  includes bit_operations_syntax
begin 

declare [[show_types]]


(* 
  Helper theorems
*)
definition is_rightmost_set :: \<open>nat \<Rightarrow> ('a::len) word \<Rightarrow> bool\<close>  where 
  "is_rightmost_set k x \<equiv> bit x k \<and> (\<forall>i\<in>{..<k}. \<not> bit x i)"


definition is_rightmost_unset :: \<open>nat \<Rightarrow> ('a::len) word \<Rightarrow> bool\<close>  where 
  "is_rightmost_unset k x \<equiv> (\<not> bit x k) \<and> (\<forall>i\<in>{..<k}. bit x i)"

(*
  Inefficient definitions
*)
(*
definition lower_unchanged :: \<open>nat \<Rightarrow> ('a::len) word \<Rightarrow> 'a word \<Rightarrow> bool\<close> where
  "lower_unchanged k x1 x2 \<equiv> (\<forall>i\<in>{..<k}. bit x1 i = bit x2 i)"

definition lower_set :: \<open>nat \<Rightarrow> ('a::len) word \<Rightarrow> bool\<close> where 
  "lower_set k x \<equiv> (\<forall>i\<in>{..<k}. bit x i)"

definition lower_unset :: \<open>nat \<Rightarrow> ('a::len) word \<Rightarrow> bool\<close> where 
  "lower_unset k x \<equiv> (\<forall>i\<in>{..<k}. \<not> bit x i)" 

definition upper_unchanged :: \<open>nat \<Rightarrow> ('a::len) word \<Rightarrow> 'a word \<Rightarrow> bool\<close> where
  "upper_unchanged k x1 x2 \<equiv> (\<forall>i\<in>{(k+1)..<LENGTH('a)}. bit x1 i = bit x2 i)"

definition upper_set :: \<open>nat \<Rightarrow> ('a::len) word \<Rightarrow> bool\<close> where 
  "upper_set k x \<equiv> (\<forall>i\<in>{(k+1 )..<LENGTH('a)}. bit x i)"

definition upper_unset :: \<open>nat \<Rightarrow> ('a::len) word \<Rightarrow> bool\<close> where 
  "upper_unset k x \<equiv> (\<forall>i\<in>{(k+1 )..<LENGTH('a)}. \<not> bit x i)" 
*)


lemma eq_length_take_bit: 
  fixes x ::\<open>'a::len word\<close>
  shows "x = take_bit LENGTH('a) x"
  by auto

lemma zeros:
  fixes x::\<open>'a::len word\<close>
  shows "x = 0 \<longleftrightarrow> (\<forall>i\<in>{..<LENGTH('a)}. \<not> bit x i)"
  by (metis bit_0_eq bit_int_code(1) bit_word_eqI lessThan_iff)
  
lemma ones:
  fixes x::\<open>'a::len word\<close>
  shows "x = -1 \<longleftrightarrow> (\<forall>i\<in>{..<LENGTH('a)}. bit x i)"
  by (meson bit_eq_iff bit_minus_1_iff lessThan_iff possible_bit_word)

lemma not_all_0s:
  fixes x::\<open>'a::len word\<close>
  shows "x \<noteq> 0 \<longrightarrow> (\<exists>k\<in>{..<LENGTH('a)}. is_rightmost_set k x)"
proof -
  have "x \<noteq> 0 \<longrightarrow> (\<exists>k\<in>{..<LENGTH('a)}. bit x k)"
    by (simp add: zeros)
  thus ?thesis
    by (metis is_rightmost_set_def bit_imp_le_length exists_least_iff lessThan_iff) 
qed

lemma not_all_1s:
  fixes x::\<open>'a::len word\<close>
  shows "x \<noteq> - 1 \<longrightarrow> (\<exists>k\<in>{..<LENGTH('a)}. is_rightmost_unset k x)"
proof -
  have "x \<noteq> - 1 \<longrightarrow> (\<exists>k\<in>{..<LENGTH('a)}.\<not> bit x k)"
    by (simp add: ones)
  thus ?thesis
    using is_rightmost_unset_def exists_least_iff 
    by (smt (verit) lessThan_iff less_induct nat_neq_iff not_bit_length)
qed

lemma to_horner_sum:
  fixes x::\<open>'a::len word\<close>
  shows "x = (\<Sum>i = 0..<LENGTH('a). push_bit i (of_bool (bit x i)))"
  by (metis take_bit_length_eq take_bit_sum)

(* theory proving horner sum split -- NOT USED*) 
lemma horner_split:
  fixes x::\<open>'a::len word\<close>
  fixes j k l::nat
  assumes "j\<le>l" "l\<le>k"
  shows "(\<Sum>i = j..<k. push_bit i (of_bool (bit x i))) =(\<Sum>i = j..<l. push_bit i (of_bool (bit x i))) + (\<Sum>i = l..<k. push_bit i (of_bool (bit x i)))"
  by (metis (full_types) assms sum.atLeastLessThan_concat)


(* horner sum but splits into 3 sums -- NOT USED*)
lemma horner_thrice_split:
  fixes x ::\<open>'a::len word\<close>
  fixes j k::nat
  assumes "k \<le> LENGTH('a)" "j\<le>k"
  shows "x = (\<Sum>i = 0..<j. push_bit i (of_bool (bit x i))) + (\<Sum>i = j..<k. push_bit i (of_bool (bit x i))) + (\<Sum>i = k..<LENGTH('a). push_bit i (of_bool (bit x i)))"
proof -
  have "x = (\<Sum>i = 0..<LENGTH('a). push_bit i (of_bool (bit x i)))"
    using to_horner_sum by blast
  hence split:"x = (\<Sum>i = 0..<k. push_bit i (of_bool (bit x i))) + (\<Sum>i = k..<LENGTH('a). push_bit i (of_bool (bit x i)))"
    using horner_split assms(1) by (simp add: sum.atLeastLessThan_concat)
  have  "(\<Sum>i = 0..<k. push_bit i (of_bool (bit x i))) = (\<Sum>i = 0..<j. push_bit i (of_bool (bit x i))) + (\<Sum>i = j..<k. push_bit i (of_bool (bit x i)))"
    using assms(2) horner_split by (simp add: sum.atLeastLessThan_concat) 
  thus ?thesis using split
    by (metis (full_types))  
qed

(*conversion of a take_bit range to push_bit drop_bit take_bit
  take_bit k x - take_bit j x equals to the sum of bits from (j..<k)
-- NOT USED*)
lemma take_bit_range_to_push_bit:
  fixes x ::\<open>'a::len word\<close>
  fixes j k::nat
  assumes "j\<le>k" 
  shows "take_bit k x - take_bit j x = push_bit j (drop_bit j (take_bit k x))"
  by (metis add_implies_diff assms bits_ident min_def take_bit_take_bit)

(*conversion of a horner sum (j..<k) to push_bit drop_bit take_bit
--NOT USED *)
lemma horner_sum_to_take_bit:
  fixes x ::\<open>'a::len word\<close>
  fixes j k::nat
  assumes "j\<le>k" 
  shows "(\<Sum>i = j..<k. push_bit i (of_bool (bit x i))) = push_bit j (drop_bit j (take_bit k x))"
proof - 
  have K: "take_bit k x = (\<Sum>i = 0..<k. push_bit i (of_bool (bit x i)))"
    by (simp add:take_bit_sum)
  also have J:"take_bit j x = (\<Sum>i = 0..<j. push_bit i (of_bool (bit x i)))" 
    by (simp add:take_bit_sum)
  have "(\<Sum>i = 0..<k. push_bit i (of_bool (bit x i))) = (\<Sum>i = 0..<j. push_bit i (of_bool (bit x i))) + (\<Sum>i = j..<k. push_bit i (of_bool (bit x i)))"
    using horner_split assms by auto
  hence "take_bit k x = take_bit j x + (\<Sum>i = j..<k. push_bit i (of_bool (bit x i)))"
    using J K by auto
  hence "(\<Sum>i = j..<k. push_bit i (of_bool (bit x i))) = take_bit k x - take_bit j x"
    by auto
  thus ?thesis 
    using take_bit_range_to_push_bit assms by auto
qed

lemma take_bit_property:
  fixes x ::\<open>'a::len word\<close>
  fixes k::nat
  shows "(\<forall>i\<in>{0..<k}. bit x i = bit (take_bit k x) i)
\<and> (\<forall>i\<in>{k..<LENGTH('a)}. \<not> bit (take_bit k x) i)"
  using bit_take_bit_iff by auto

lemma take_bit_range_property:
  fixes x ::\<open>'a::len word\<close>
  fixes j k::nat
  shows "\<forall>i\<in>{..<j}. \<not> bit (push_bit j (drop_bit j (take_bit k x))) i
\<and> (\<forall>i\<in>{j..<k}. bit (push_bit j (drop_bit j (take_bit k x))) i = bit x i)
\<and> (\<forall>i\<in>{k..<LENGTH('a)}. \<not> bit (push_bit j (drop_bit j (take_bit k x))) i)"
proof - 
  have clause1:"\<forall>i\<in>{..<j}. \<not> bit (push_bit j (drop_bit j (take_bit k x))) i"
    by (simp add: bit_push_bit_iff)
  have clause2: "(\<forall>i\<in>{j..<k}. bit (push_bit j (drop_bit j (take_bit k x))) i = bit x i)"
  proof -
    have "\<forall>i\<in>{j..<LENGTH('a)}. bit x i =  bit (push_bit j (drop_bit j x)) i " 
      using bits_ident bit_disjunctive_add_iff by (simp add: bit_drop_bit_eq bit_push_bit_iff) 
    thus ?thesis
      by (metis atLeastLessThan_iff bit_imp_le_length bit_take_bit_iff drop_bit_take_bit take_bit_push_bit)
  qed
  have clause3:"(\<forall>i\<in>{k..<LENGTH('a)}. \<not> bit (push_bit j (drop_bit j (take_bit k x))) i)"
    by (metis drop_bit_take_bit take_bit_property take_bit_push_bit)
  thus ?thesis using clause1 clause2 by auto
qed

lemma mask_property:
  fixes x::\<open>'a::len word\<close>
  fixes k::nat
  assumes "k \<le> LENGTH('a)"
  shows "\<forall>i\<in>{..<k}.bit ((mask k)::'a word) i
\<and>(\<forall>i\<in>{k..}. \<not> bit ((mask k)::'a word) i)"
  by (simp add: Word.bit_mask_iff assms)

(* NOT USED - not using horner's sum*)
lemma kth_power_minus_one_conversion:
  fixes k::nat
  shows "push_bit k 1 - 1 = (\<Sum>i = 0..<k. push_bit i 1)"
  by (metis lessThan_atLeast0 lessThan_def mask_eq_sum_exp push_bit_of_1 sum.cong)

lemma push_bit_1_property:
  fixes x::\<open>'a::len word\<close>
  fixes k::nat
  assumes "k < LENGTH('a)"
  shows "(\<forall>i\<in>{..<LENGTH('a)}. bit (push_bit k (1::'a word)) i = (i=k))"
  using assms bit_exp_iff possible_bit_word push_bit_of_1 by auto  

lemma kth_power_minus_one_property:
  fixes x::\<open>'a::len word\<close>
  fixes k::nat
  assumes "k \<le> LENGTH('a)"
  shows "(\<forall>i\<in>{..<k}. bit (push_bit k (1::'a word) - 1) i)
\<and> (\<forall>i\<in>{k..<LENGTH('a)}. \<not>bit (push_bit k (1::'a word) - 1) i)"
  using assms mask_eq_exp_minus_1 bit_mask_iff
  by (metis (mono_tags) atLeastLessThan_iff exp_eq_zero_iff le_trans lessThan_iff
      linorder_not_less possible_bit_def push_bit_of_1)

(*
  2-1 Manipulating Rightmost Bits
*)

lemma minus_one_to_bit_ops:
  fixes x::\<open>'a::len word\<close>
  fixes k::nat
  assumes "k\<in>{..<LENGTH('a)}" "is_rightmost_set k x"
  shows "x-1 = mask k + push_bit (k+1 ) (drop_bit (k+1 ) (take_bit LENGTH('a) x))"
proof -
  have ident: "x = take_bit (k+1 ) x + push_bit (k+1 ) (drop_bit (k+1 ) x)"
    using bits_ident add.commute by metis 
  have take_suc_K: "\<forall>i\<in>{..<LENGTH('a)}.bit (take_bit (k+1 ) x) i = (i = k)"
    using bit_take_bit_iff is_rightmost_set_def assms
    by (metis Suc_eq_plus1 lessThan_iff less_Suc_eq) 
  have push_bit_K: "\<forall>i\<in>{..<LENGTH('a)}.bit (push_bit k (1::'a word)) i = (i = k)"
    using assms(2) bit_exp_iff possible_bit_word push_bit_of_1 by force 
  have "(\<forall>i\<in>{..<LENGTH('a)}. bit (push_bit k (1::'a word)) i  
= bit (take_bit (k+1 ) x) i)"
    using take_suc_K push_bit_K assms  by (metis)
  hence "(push_bit k (1::'a word) = take_bit (k+1 ) x)"
    using bit_word_eqI by auto
  hence X:"x = push_bit k 1 + push_bit (k+1 ) (drop_bit (k+1 ) x)"
    using ident by presburger 
  have "push_bit k (1::'a word) - 1 = mask k"
    by (simp add: mask_eq_exp_minus_1) 
  thus ?thesis using assms X
    by (metis diff_add_eq eq_length_take_bit) 
qed

lemma plus_one_to_bit_ops:
  fixes x::\<open>'a::len word\<close>
  fixes k::nat
  assumes "k\<in>{..<LENGTH('a)}" "is_rightmost_unset k x"
  shows "x+1 = push_bit k 1 + push_bit (k+1 ) (drop_bit (k+1 ) (take_bit LENGTH('a) x))"
proof -
  have ident: "x = take_bit (k+1 ) x + push_bit (k+1 ) (drop_bit (k+1 ) x)"
    using bits_ident add.commute by metis 
  have take_suc_K: "(\<forall>i\<in>{..<LENGTH('a)}.bit (take_bit (k+1) x) i = (i < k))"
    using bit_take_bit_iff assms is_rightmost_unset_def
    by (metis Suc_eq_plus1 add_cancel_right_left add_less_mono lessThan_iff
        nat_neq_iff not_less_eq plus_1_eq_Suc)
  have mask_K: "(\<forall>i\<in>{..<LENGTH('a)}.bit ((mask k)::'a word) i = (i < k))"
    by (simp add: bit_mask_iff)
  have "(\<forall>i\<in>{..<LENGTH('a)}. bit ((mask k)::'a word) i  
= bit (take_bit (k+1 ) x) i)"
    using take_suc_K mask_K by blast
  hence "take_bit (k+1 ) x = mask k"
    using bit_word_eqI by auto 
  hence X:"x = mask k
+ push_bit (k+1 ) (drop_bit (k+1 ) x)"
    using ident by auto
  thus ?thesis 
    using eq_length_take_bit inc_mask_eq_exp
    by (metis diff_add_eq diff_minus_eq_add push_bit_of_1)
qed
    

lemma minus_one_property_base_case:
  fixes x::\<open>'a::len word\<close>
  shows "x = 0 \<longrightarrow> (\<forall>i\<in>{..<LENGTH('a)}. bit (x-1) i)"
  by auto

lemma minus_one_property_helper:
  fixes x::\<open>'a::len word\<close>
  fixes k::nat
  assumes "k\<in>{..<LENGTH('a)}" "is_rightmost_set k x"
  shows "(\<forall>i\<in>{..<k}. bit (x-1) i) 
  \<and> (\<not> bit (x-1) k) 
  \<and> (\<forall>i\<in>{(k+1 )..<LENGTH('a)}. bit (x-1) i = bit x i)"
proof -
  have CONV:"x-1 = mask k
+ push_bit (k+1) (drop_bit (k+1) (take_bit LENGTH('a) x))"
    using assms minus_one_to_bit_ops by blast  
  have pdt1:"(\<forall>i\<in>{..<(k+1)}. 
\<not> bit (push_bit (k+1 ) (drop_bit (k+1) (take_bit LENGTH('a) x))) i)"
    using take_bit_range_property by blast
  have pdt2: "(\<forall>i\<in>{(k+1)..<LENGTH('a)}. 
    bit x i = bit (push_bit (k+1) (drop_bit (k+1) (take_bit LENGTH('a) x))) i)"
    using take_bit_range_property
    by (metis add_eq_0_iff_both_eq_0 lessThan_iff not_gr_zero zero_neq_one)
  have b1:"(\<forall>i\<in>{..<k}. bit (mask k + push_bit (k+1 ) (drop_bit (k+1 ) (take_bit LENGTH('a) x))) i)"
    using pdt1 assms is_rightmost_set_def
    by (simp add: bit_disjunctive_add_iff bit_mask_iff bit_push_bit_iff)
  have b2: "(\<forall>i\<in>{k..<LENGTH('a)}. bit (mask k + push_bit (k+1 ) (drop_bit (k+1 ) (take_bit LENGTH('a) x))) i = bit (push_bit (k+1) (drop_bit (k+1) (take_bit LENGTH('a) x)))  i)"
    using mask_property pdt1 pdt2 
      bit_disjunctive_add_iff assms is_rightmost_set_def
    by (smt (verit, ccfv_threshold) atLeastLessThan_iff bit_mask_iff
        bit_take_bit_iff eq_length_take_bit lessThan_iff linorder_not_less
        mask_eq_exp_minus_1 nat_less_le push_bit_of_1)
  hence base:"(\<forall>i\<in>{..<k}. bit (x-1) i)
    \<and> (\<forall>i\<in>{k..<LENGTH('a)}. bit (x-1) i = bit (push_bit (k+1 ) (drop_bit (k+1 ) (take_bit LENGTH('a) x))) i)"
    using CONV b1 b2 by presburger
  hence clause12: "(\<forall>i\<in>{..<k}. bit (x-1) i) \<and> \<not> bit (x-1) k"
    using pdt1 assms  atLeastLessThan_iff
    by (metis Orderings.order_eq_iff Suc_eq_plus1 bit_imp_le_length bit_push_bit_iff
        less_Suc_eq linorder_not_less)
  have "(\<forall>i\<in>{(k+1 )..<LENGTH('a)}. bit (x-1) i = bit (push_bit (k+1 ) (drop_bit (k+1 ) (take_bit LENGTH('a) x))) i)"
    using base assms by simp
  hence clause3:"(\<forall>i\<in>{(k+1 )..<LENGTH('a)}. bit (x-1) i = bit x i)"
    using pdt2 assms by auto
  thus ?thesis 
    using clause12 by auto
qed

lemma minus_one_property:
  fixes x::\<open>'a::len word\<close>
  shows "if x = 0 then (\<forall>i\<in>{..<LENGTH('a)}. bit (x-1) i)
else (\<exists>k\<in>{..<LENGTH('a)}. is_rightmost_set k x
  \<and> (\<forall>i\<in>{..<k}. bit (x-1) i) 
  \<and> (\<not> bit (x-1) k) 
  \<and> (\<forall>i\<in>{(k+1 )..<LENGTH('a)}. bit (x-1) i = bit x i))"
  using minus_one_property_helper minus_one_property_base_case not_all_0s
  by (smt (verit, del_insts)) 
 


lemma plus_one_property_base_case:
  fixes x::\<open>'a::len word\<close>
  shows "x = - 1 \<longrightarrow> (\<forall>i\<in>{..<LENGTH('a)}. \<not> bit (x+1) i)"
  by auto

lemma plus_one_property_helper:
  fixes x::\<open>'a::len word\<close>
  fixes k::nat
  assumes "k\<in>{..<LENGTH('a)}" "is_rightmost_unset k x"
  shows "(\<forall>i\<in>{..<k}.\<not> bit (x+1) i) 
\<and> (bit (x+1) k) 
\<and> (\<forall>i\<in>{(k+1 )..<LENGTH('a)}. bit (x+1) i = bit x i)"
proof -
  have CONV:"x+1 = push_bit k 1 + push_bit (k+1 ) (drop_bit (k+1 ) (take_bit LENGTH('a) x))"
    using assms plus_one_to_bit_ops by blast
  have push_bitK:"(bit (push_bit k (1::'a word)) k) \<and> (\<forall>i\<in>{0..<k}. \<not> bit (push_bit k (1::'a word)) i) \<and> (\<forall>i\<in>{(k+1 )..<LENGTH('a)}. \<not> bit (push_bit k (1::'a word)) i)"
    using assms(1) bit_exp_iff by fastforce
  have pdt1:"(\<forall>i\<in>{..<(k+1 )}. 
\<not> bit (push_bit (k+1 ) (drop_bit (k+1 ) (take_bit LENGTH('a) x))) i)"
    using take_bit_range_property by blast
  have pdt2: "(\<forall>i\<in>{(k+1 )..<LENGTH('a)}. 
    bit x i = bit (push_bit (k+1) (drop_bit (k+1 ) (take_bit LENGTH('a) x))) i)"
    using take_bit_range_property
    by (metis Suc_eq_plus1 atMost_iff eq_imp_le lessThan_Suc_atMost)
  have "(\<forall>i\<in>{..<k}.\<not> bit (push_bit k 1  + push_bit (k+1 ) (drop_bit (k+1 ) (take_bit LENGTH('a) x))) i)
    \<and>(bit (push_bit k 1  + push_bit (k+1 ) (drop_bit (k+1 ) (take_bit LENGTH('a) x))) k) 
\<and> (\<forall>i\<in>{(k+1 )..<LENGTH('a)}. bit (push_bit k 1  + push_bit (k+1 ) (drop_bit (k+1 ) (take_bit LENGTH('a) x))) i = bit (push_bit (k+1) (drop_bit (k+1) (take_bit LENGTH('a) x)))  i)"
    using pdt1 pdt2 bit_disjunctive_add_iff push_bitK
    by (smt (verit, best) Suc_eq_plus1 Suc_leD bit_exp_iff bit_push_bit_iff
        lessThan_atLeast0 lessThan_iff less_iff_succ_less_eq linorder_not_less
        nat_less_le push_bit_eq_mult push_bit_of_1)
  hence base:"(\<forall>i\<in>{..<k}. \<not> bit (x+1) i)
    \<and>(bit (x+1) k) \<and> (\<forall>i\<in>{(k+1 )..<LENGTH('a)}. bit (x+1) i = bit (push_bit (k+1 ) (drop_bit (k+1 ) (take_bit LENGTH('a) x))) i)"
    using CONV pdt1 pdt2 by auto
  hence clause12: "(\<forall>i\<in>{..<k}.\<not>bit (x+1) i) \<and>  bit (x+1) k"
    using pdt1 atLeastLessThan_iff by blast
  have "\<forall>i\<in>{(k+1 )..<LENGTH('a)}. bit (x+1) i = bit (push_bit (k+1 ) (drop_bit (k+1 ) (take_bit LENGTH('a) x))) i"
    using base by auto
  hence clause3:"\<forall>i\<in>{(k+1 )..<LENGTH('a)}. bit (x+1) i = bit x i"
    using pdt2 by auto
  thus ?thesis
    using clause12 by auto
qed 

lemma plus_one_property:
  fixes x::\<open>'a::len word\<close>
  shows "if x=-1 then (\<forall>i\<in>{..<LENGTH('a)}. \<not> bit (x+1) i)
else (\<exists>k\<in>{..<LENGTH('a)}. is_rightmost_unset k x 
  \<and> (\<forall>i\<in>{..<k}.\<not> bit (x+1) i) 
  \<and> (bit (x+1) k) 
  \<and> (\<forall>i\<in>{(k+1 )..<LENGTH('a)}. bit (x+1) i = bit x i))"
  using plus_one_property_helper plus_one_property_base_case not_all_1s
  by (smt (verit, ccfv_threshold))

lemma negative_property_helper:
  fixes x::\<open>'a::len word\<close>
  fixes k::nat
  assumes "x\<noteq>0" "k\<in>{..<LENGTH('a)}" "is_rightmost_set k x"
  shows "(\<forall>i\<in>{..<k}.\<not> bit (-x) i) 
\<and> (bit (-x) k) 
\<and> (\<forall>i\<in>{(k+1 )..<LENGTH('a)}. bit (-x) i = (\<not> (bit x i)))"
  using assms bit_minus_iff minus_one_property_helper is_rightmost_set_def
atLeastLessThan_iff bit_imp_le_length possible_bit_word
  by (metis (mono_tags, opaque_lifting))


lemma negative_property:
  fixes x::\<open>'a::len word\<close>
  shows "if x = 0 then (\<forall>i\<in>{..<LENGTH('a)}.\<not> bit (-x) i)
else (\<exists>k\<in>{..<LENGTH('a)}. is_rightmost_set k x
\<and> (\<forall>i\<in>{..<k}. \<not> bit (-x) i) 
\<and> (bit (-x) k) 
\<and> (\<forall>i\<in>{(k+1 )..<LENGTH('a)}. bit (-x) i = (\<not> (bit x i))))"
  using not_all_0s negative_property_helper
  by (metis add.inverse_neutral zeros) 

lemma unset_rightmost_set_bit_helper:
  fixes x::\<open>'a::len word\<close>
  fixes k::nat
  assumes "x\<noteq>0" "k\<in>{..<LENGTH('a)}" "is_rightmost_set k x"
  shows " ((\<forall>i\<in>{..<k}. bit (x AND (x-1)) i = bit x i)
  \<and> \<not> bit (x AND (x-1)) k
  \<and> (\<forall>i \<in> {(k+1 )..<LENGTH('a)}.  bit x i = bit (x AND (x-1)) i))"
  using assms bit_and_iff minus_one_property_helper is_rightmost_set_def
  by metis

lemma unset_rightmost_set_bit:
  fixes x::\<open>'a::len word\<close>
  assumes "x' = x AND (x-1)" 
  shows "if x = 0 then (\<forall>i\<in>{..<LENGTH('a)}. \<not> bit (x') i)
else (\<exists>k\<in>{..<LENGTH('a)}. is_rightmost_set k x 
  \<and> (\<forall>i\<in>{..<k}. bit x' i = bit x i)
  \<and> \<not> bit x' k
  \<and> (\<forall>i \<in> {(k+1 )..<LENGTH('a)}.  bit x i = bit x' i))"
  using unset_rightmost_set_bit_helper not_all_0s bit_and_iff zeros assms
  by (smt (verit, del_insts))
    

lemma set_rightmost_unset_bit_helper:
  fixes x::\<open>'a::len word\<close>
  fixes k::nat
  assumes "k\<in>{..<LENGTH('a)}" "is_rightmost_unset k x"
  shows "(\<forall>i\<in>{..<k}. bit (x OR (x+1)) i)
  \<and>  bit (x OR (x+1)) k
  \<and> (\<forall>i \<in> {(k+1 )..<LENGTH('a)}.  bit x i = bit (x OR (x+1)) i)"
  using plus_one_property_helper assms bit_or_iff is_rightmost_unset_def
  by blast

lemma set_rightmost_unset_bit:
  fixes x::\<open>'a::len word\<close>
  assumes "x' = x OR x + 1"
  shows "if x = -1 then (\<forall>i\<in>{..<LENGTH('a)}. bit x' i)
else (\<exists>k\<in>{..<LENGTH('a)}. is_rightmost_unset k x 
  \<and> (\<forall>i\<in>{..<k}. bit x' i)
  \<and>  bit x' k
  \<and> (\<forall>i \<in> {(k+1 )..<LENGTH('a)}.  bit x' i = bit x i))"
  using set_rightmost_unset_bit_helper not_all_1s bit_or_iff ones assms
  by (smt (verit, ccfv_threshold))

lemma unset_trailling_1s_helper:
  fixes x::\<open>'a::len word\<close>
  fixes k::nat
  assumes "k\<in>{..<LENGTH('a)}" "is_rightmost_unset k x"
  shows "(\<forall>i\<in>{..<k}. \<not> bit (x AND (x+1)) i)
  \<and> \<not> bit (x AND (x+1)) k
  \<and> (\<forall>i \<in> {(k+1 )..<LENGTH('a)}.  bit x i = bit (x AND (x+1)) i)"
  using plus_one_property_helper assms bit_and_iff is_rightmost_unset_def
  by blast

lemma unset_trailling_1s:
  fixes x::\<open>'a::len word\<close>
  assumes "x' = x AND (x+1)"
  shows "if x = -1  then (\<forall>i \<in> {..<LENGTH('a)}. \<not>bit x' i)
else (\<exists>k\<in>{..<LENGTH('a)}. is_rightmost_unset k x
  \<and> (\<forall>i\<in>{..<k}.\<not> bit x' i)
  \<and> \<not>  bit x' k
  \<and> (\<forall>i \<in> {(k+1 )..<LENGTH('a)}.  bit x i = bit x' i))"
  using unset_trailling_1s_helper not_all_1s bit_and_iff ones plus_one_property assms
  by (smt (verit, ccfv_threshold))

lemma set_trailling_0s_helper:
  fixes x::\<open>'a::len word\<close>
  fixes k::nat
  assumes "x\<noteq>0" "k\<in>{..<LENGTH('a)}" "is_rightmost_set k x "
  shows "(\<forall>i\<in>{..<k}.  bit (x OR (x-1)) i)
  \<and>  bit (x OR (x-1)) k
  \<and> (\<forall>i \<in> {(k+1 )..<LENGTH('a)}.  bit x i = bit (x OR (x-1)) i)"
  using assms bit_or_iff minus_one_property_helper is_rightmost_set_def
  by blast

lemma set_trailling_0s:
  fixes x::\<open>'a::len word\<close>
  assumes "x' = x OR (x-1)"
  shows "if x = 0 then (\<forall>i\<in>{..<LENGTH('a)}. bit x' i)
else (\<exists>k\<in>{..<LENGTH('a)}. is_rightmost_set k x
  \<and> (\<forall>i\<in>{..<k}.  bit x' i)
  \<and>  bit x' k
  \<and> (\<forall>i \<in> {(k+1 )..<LENGTH('a)}.  bit x i = bit x' i))"
  using set_trailling_0s_helper minus_one_property zeros bit_or_iff assms
  by (smt (verit, del_insts))

lemma single_1_at_rightmost_unset_helper:
  fixes x::\<open>'a::len word\<close>
  fixes k::nat
  assumes "k\<in>{..<LENGTH('a)}" "is_rightmost_unset k x"
  shows "(\<forall>i\<in>{..<k}. \<not> bit ((NOT x) AND (x+1)) i)
  \<and>  bit ((NOT x) AND (x+1)) k
  \<and> (\<forall>i \<in> {(k+1 )..<LENGTH('a)}.  \<not> bit ((NOT x) AND (x+1)) i)"
  using plus_one_property_helper assms bit_and_iff bit_not_iff_eq is_rightmost_unset_def
  by (smt (verit, ccfv_SIG) exp_eq_0_imp_not_bit)

lemma single_1_at_rightmost_unset:
  fixes x::\<open>'a::len word\<close>
  assumes "x' = (NOT x) AND (x+1)"
  shows "if x = -1 then (\<forall>i \<in> {..<LENGTH('a)}. \<not>bit x' i)
else (\<exists>k\<in>{..<LENGTH('a)}. is_rightmost_unset k x
  \<and> (\<forall>i\<in>{..<k}. \<not> bit x' i)
  \<and>  bit x' k
  \<and> (\<forall>i \<in> {(k+1 )..<LENGTH('a)}.  \<not> bit x' i))"
  using single_1_at_rightmost_unset_helper not_all_1s assms
  by (smt (verit, del_insts) bit_and_iff plus_one_property)
 

lemma single_0_at_rightmost_set_helper:
  fixes x::\<open>'a::len word\<close>
  fixes k::nat
  assumes "x\<noteq>0" "k\<in>{..<LENGTH('a)}" "is_rightmost_set k x"
  shows "(\<forall>i\<in>{..<k}.  bit ((NOT x) OR (x-1)) i)
  \<and> \<not> bit ((NOT x) OR (x-1)) k
  \<and> (\<forall>i \<in> {(k+1 )..<LENGTH('a)}.  bit ((NOT x) OR (x-1)) i)"
  using assms bit_or_iff bit_not_iff_eq is_rightmost_set_def
  by (metis (no_types, opaque_lifting) atLeastLessThan_iff bit_not_iff
      minus_one_property_helper possible_bit_word)



lemma single_0_at_rightmost_set:
  fixes x::\<open>'a::len word\<close>
  assumes "x' = (NOT x) OR (x-1)"
  shows "if x = 0 then (\<forall>i\<in>{..<LENGTH('a)}. bit x' i)
else (\<exists>k\<in>{..<LENGTH('a)}. is_rightmost_set k x
  \<and> (\<forall>i\<in>{..<k}.  bit x' i)
  \<and> \<not> bit x' k
  \<and> (\<forall>i \<in> {(k+1 )..<LENGTH('a)}. bit x' i))"
  using single_0_at_rightmost_set_helper not_all_0s assms
  by fastforce

lemma ones_for_traillings_0s_1_helper:
  fixes x::\<open>'a::len word\<close>
  fixes k::nat
  assumes "x\<noteq>0" "k\<in>{..<LENGTH('a)}" "is_rightmost_set k x"
  shows "(\<forall>i\<in>{..<k}.  bit ((NOT x) AND (x-1)) i)
  \<and> \<not> bit ((NOT x) AND (x-1)) k
  \<and> (\<forall>i \<in> {(k+1 )..<LENGTH('a)}.\<not>bit ((NOT x) AND (x-1)) i)"
  using assms bit_and_iff minus_one_property_helper 
    bit_not_iff impossible_bit is_rightmost_set_def
  by (smt (verit, ccfv_SIG))

lemma ones_for_traillings_0s_1:
  fixes x::\<open>'a::len word\<close>
  assumes "x' = (NOT x) AND (x-1)"
  shows "if x = 0 then (\<forall>i\<in>{..<LENGTH('a)}. bit x' i)
else (\<exists>k\<in>{..<LENGTH('a)}. is_rightmost_set k x
  \<and> (\<forall>i\<in>{..<k}.  bit ((NOT x) AND (x-1)) i)
  \<and> \<not> bit x' k
  \<and> (\<forall>i \<in> {(k+1 )..<LENGTH('a)}.\<not>bit x' i))"
  using ones_for_traillings_0s_1_helper not_all_0s assms
  by fastforce

lemma ones_for_traillings_0s_2_helper:
  fixes x::\<open>'a::len word\<close>
  fixes k::nat
  assumes "x\<noteq>0" "k\<in>{..<LENGTH('a)}" "is_rightmost_set k x"
  shows "(\<forall>i\<in>{..<k}.  bit (NOT( x OR (-x))) i)
  \<and> \<not> bit (NOT( x OR (-x))) k
  \<and> (\<forall>i \<in> {(k+1 )..<LENGTH('a)}.\<not>bit (NOT( x OR (-x))) i)"
  using assms by (simp add: minus_eq_not_minus_1 ones_for_traillings_0s_1_helper)

lemma ones_for_traillings_0s_2:
  fixes x::\<open>'a::len word\<close>
  assumes "x' = NOT( x OR (-x))"
  shows "if x = 0 then (\<forall>i\<in>{..<LENGTH('a)}. bit x' i)
else (\<exists>k\<in>{..<LENGTH('a)}. is_rightmost_set k x
  \<and> (\<forall>i\<in>{..<k}.  bit x' i)
  \<and> \<not> bit x' k
  \<and> (\<forall>i \<in> {(k+1 )..<LENGTH('a)}.\<not>bit x' i))"
  using not_all_0s ones_for_traillings_0s_2_helper assms 
  by fastforce 


lemma ones_for_traillings_0s_3_helper:
  fixes x::\<open>'a::len word\<close>
  fixes k::nat
  assumes "x\<noteq>0" "k\<in>{..<LENGTH('a)}" "is_rightmost_set k x"
  shows "(\<forall>i\<in>{..<k}.  bit ((x AND (-x))-1) i)
  \<and> \<not> bit ((x AND (-x))-1) k
  \<and> (\<forall>i \<in> {(k+1 )..<LENGTH('a)}.\<not> bit ((x AND (-x))-1) i)"
  using assms bit_and_iff minus_one_property_helper 
    negative_property_helper is_rightmost_set_def
  by (smt (verit) add.inverse_neutral negative_property)

lemma ones_for_traillings_0s_3:
  fixes x::\<open>'a::len word\<close>
  assumes "x' = (x AND (-x))-1"
  shows "if x = 0 then (\<forall>i\<in>{..<LENGTH('a)}. bit x' i)
else (\<exists>k\<in>{..<LENGTH('a)}. is_rightmost_set k x
  \<and> (\<forall>i\<in>{..<k}.  bit x' i)
  \<and> \<not> bit x' k
  \<and> (\<forall>i \<in> {(k+1 )..<LENGTH('a)}.\<not> bit x' i))"
  using not_all_0s ones_for_traillings_0s_3_helper assms
  by fastforce

lemma zeros_for_trailing_1s_helper:
  fixes x::\<open>'a::len word\<close>
  fixes k::nat
  assumes "k\<in>{..<LENGTH('a)}" "is_rightmost_unset k x"
  shows "(\<forall>i\<in>{..<k}. \<not> bit ((NOT x) OR (x+1)) i)
  \<and> bit ((NOT x) OR (x+1)) k
  \<and> (\<forall>i \<in> {(k+1 )..<LENGTH('a)}. bit ((NOT x) OR (x+1)) i)"
  using assms bit_or_iff bit_not_iff_eq plus_one_property_helper
  by (metis (mono_tags, opaque_lifting) atLeastLessThan_iff bit_not_iff
      is_rightmost_unset_def possible_bit_word)

lemma zeros_for_trailing_1s:
  fixes x::\<open>'a::len word\<close>
  assumes "x' = (NOT x) OR (x+1)"
  shows "if x = -1 then (\<forall>i \<in> {..<LENGTH('a)}. \<not> bit x' i)
else (\<exists>k\<in>{..<LENGTH('a)}. is_rightmost_unset k x
  \<and> (\<forall>i\<in>{..<k}. \<not> bit x' i)
  \<and> bit x' k
  \<and> (\<forall>i \<in> {(k+1 )..<LENGTH('a)}. bit x' i))"
  using zeros_for_trailing_1s_helper not_all_1s assms
  by (smt (verit, ccfv_threshold) bit_not_iff bit_or_iff ones
      plus_one_property) 

lemma isolate_rightmost_set_bit_helper:
  fixes x::\<open>'a::len word\<close>
  fixes k::nat
  assumes "x\<noteq>0" "k\<in>{..<LENGTH('a)}" "is_rightmost_set k x"
  shows "(\<forall>i\<in>{..<k}. \<not>  bit (x AND (-x)) i)
  \<and>  bit (x AND (-x)) k
  \<and> (\<forall>i \<in> {(k+1 )..<LENGTH('a)}.\<not> bit (x AND (-x)) i)"
  using assms bit_and_iff negative_property_helper is_rightmost_set_def
  by blast

lemma isolate_rightmost_set_bit:
  fixes x::\<open>'a::len word\<close>
  assumes "x' = x AND (-x)"
  shows "if x = 0 then (\<forall>i\<in>{..<LENGTH('a)}. \<not> bit (x AND (-x)) i)
else (\<exists>k\<in>{..<LENGTH('a)}. is_rightmost_set k x
  \<and> (\<forall>i\<in>{..<k}. \<not>  bit x' i)
  \<and>  bit x' k
  \<and> (\<forall>i \<in> {(k+1 )..<LENGTH('a)}.\<not> bit x' i))"
  using not_all_0s isolate_rightmost_set_bit_helper assms
  by fastforce

lemma ones_at_tralling_0s_and_rightmost_set_helper:
  fixes x::\<open>'a::len word\<close>
  fixes k::nat
  assumes "x\<noteq>0" "k\<in>{..<LENGTH('a)}" "is_rightmost_set k x"
  shows "(\<forall>i\<in>{..<k}.  bit (x XOR (x-1)) i)
  \<and>  bit  (x XOR (x-1)) k
  \<and> (\<forall>i \<in> {(k+1 )..<LENGTH('a)}.\<not> bit  (x XOR (x-1)) i)"
  using assms bit_xor_iff minus_one_property_helper is_rightmost_set_def
  by blast

lemma ones_at_tralling_0s_and_rightmost_set:
  fixes x::\<open>'a::len word\<close>
  assumes "x' = x XOR (x-1)"
  shows "if x = 0 then (\<forall>i\<in>{..<k}. \<not> bit x i)
else (\<exists>k\<in>{..<LENGTH('a)}. is_rightmost_set k x
  \<and> (\<forall>i\<in>{..<k}.  bit x' i)
  \<and>  bit  x' k
  \<and> (\<forall>i \<in> {(k+1 )..<LENGTH('a)}.\<not> bit x' i))"
  using not_all_0s ones_at_tralling_0s_and_rightmost_set_helper assms
  by fastforce

lemma ones_at_tralling1s_and_rightmost_unset_helper:
  fixes x::\<open>'a::len word\<close>
  fixes k::nat
  assumes "k\<in>{..<LENGTH('a)}" "is_rightmost_unset k x"
  shows "(\<forall>i\<in>{..<k}.  bit (x XOR (x+1)) i)
  \<and> bit (x XOR (x+1)) k
  \<and> (\<forall>i \<in> {(k+1 )..<LENGTH('a)}. \<not> bit (x XOR (x+1)) i)"
  using assms bit_xor_iff plus_one_property_helper is_rightmost_unset_def
  by blast

lemma ones_at_tralling1s_and_rightmost_unset:
  fixes x::\<open>'a::len word\<close>
  assumes "x' = x XOR (x+1)"
  shows "if x = -1 then (\<forall>i \<in> {..<LENGTH('a)}. bit x' i)
else (\<exists>k\<in>{..<LENGTH('a)}. is_rightmost_unset k x
  \<and> (\<forall>i\<in>{..<k}.  bit x' i)
  \<and> bit x' k
  \<and> (\<forall>i \<in> {(k+1 )..<LENGTH('a)}. \<not> bit x' i))"
  using ones_at_tralling1s_and_rightmost_unset_helper not_all_1s assms
  by (smt (verit, ccfv_threshold) bit_xor_iff ones plus_one_property)

(*lemma unset_rightmost_contiguous_1s_1_helper:
  fixes x::\<open>'a::len word\<close>
  fixes j k::nat
  assumes "j<k" "k\<in>{..<LENGTH('a)}" "is_rightmost_set j x" "\<forall>i\<in>{j..<k}. bit x i" "\<not>bit x k \<or> k = LENGTH('a)"
  shows "(\<forall>i\<in>{..<k}. \<not> bit (((x OR (x-1))+1) AND x) i)
  \<and> (\<forall>i \<in> {k..<LENGTH('a)}. bit (((x OR (x-1))+1) AND x) i = bit x i)"
proof -
   have J: "bit x j"
    by (simp add: assms(1,4)) 
  have minus_one:"(\<forall>i\<in>{..<j}. bit (x - 1) i)  
  \<and> \<not> bit (x - 1) j 
  \<and> (\<forall>i\<in>{(Suc j)..<LENGTH('a)}. bit (x - 1) i = bit x i)"
    using J assms(1,2,3) minus_one_property_helper bit_imp_le_length by blast

  have trail1sJ:"(\<forall>i\<in>{..<j}.  bit (x OR (x-1)) i)
  \<and>  bit (x OR (x-1)) j
  \<and> (\<forall>i \<in> {(Suc j)..<LENGTH('a)}.  bit x i = bit (x OR (x-1)) i)"
    using J assms(1,2,3) minus_one bit_or_iff by (metis)

  have Xm1K:"\<not>bit x k \<longrightarrow> \<not> bit (x-1) k" 
    using assms(1,2) minus_one by auto 
  have K1: "(\<forall>i\<in>{j..<k}.  bit (x OR (x-1)) i)"
    using assms(4) bit_or_iff by blast
  have K2_1: "\<not>bit x k \<longrightarrow> \<not> bit (x OR (x-1)) k"
    using assms(5) Xm1K bit_or_iff by blast
  have base:"(\<forall>i\<in>{..<k}. bit (x OR (x-1)) i)
  \<and> (\<forall>i \<in> {k..<LENGTH('a)}.  bit x i = bit (x OR (x-1)) i)"
    using trail1sJ K1 assms(1) by auto 

  have "\<not>bit x k \<longrightarrow> (\<forall>i\<in>{..<k}. \<not> bit ((x OR (x-1))+1) i)
  \<and> bit ((x OR (x-1)) + 1) k
  \<and> (\<forall>i \<in> {(k+1 )..<LENGTH('a)}.  bit x i = bit ((x OR (x-1))+1) i)"
    using base assms(2) plus_one_property_helper is_rightmost_unset_def by auto
  hence "\<not>bit x k \<longrightarrow> (\<forall>i\<in>{..<k}. \<not> bit (((x OR (x-1))+1)AND x) i)
  \<and> \<not> bit (((x OR (x-1))+1)AND x) k
  \<and> (\<forall>i \<in> {(k+1 )..<LENGTH('a)}.  bit x i = bit (((x OR (x-1))+1)AND x) i)"
    using bit_and_iff by blast 
  hence existK:"\<not>bit x k \<longrightarrow> ?thesis"
    by (metis atLeastLessThan_iff less_Suc_eq linorder_not_less)

  have "k = LENGTH('a) \<longrightarrow> (\<forall>i\<in>{..<LENGTH('a)}. bit (x OR (x-1)) i)"
    using base by auto
  hence "k = LENGTH('a) \<longrightarrow> (x OR (x-1)) = -1"
    using assms(2) by blast
  hence "k = LENGTH('a) \<longrightarrow> (x OR (x-1)+1) = 0"
    using assms(2) by blast
  hence "k = LENGTH('a) \<longrightarrow> ?thesis"
    using assms(2) bit_and_iff by auto
  thus ?thesis using existK
    using assms(5) by fastforce
qed
 
lemma unset_rightmost_contiguous_1s_:
  fixes x::\<open>'a::len word\<close>
  shows "if x = 0 then (\<forall>i \<in> {..<LENGTH('a)}. \<not> bit (((x OR (x-1))+1) AND x) i)
else x\<noteq> 0" by auto
*)


(*De Morgan Law Extended*)
lemma De_Morgan_Law_Extended_1:
  shows "NOT (x AND y) = (NOT x) OR (NOT y)"
  by simp

lemma De_Morgan_Law_Extended_2:
  shows "NOT (x OR y) = (NOT x) AND (NOT y)"
  by simp

lemma De_Morgan_Law_Extended_3:
  shows "NOT (x+1) = (NOT x) - 1"
  using not_add_distrib by blast

lemma De_Morgan_Law_Extended_4:
  shows "NOT (x-1) = (NOT x) + 1"
  using not_diff_distrib by blast

lemma De_Morgan_Law_Extended_5:
  shows "NOT (-x) = x - 1"
  by (simp add: decr_eq_not_minus)

lemma De_Morgan_Law_Extended_6:
  shows "NOT (x XOR y) = (NOT x) XOR y"
  by simp

lemma De_Morgan_Law_Extended_8:
  shows "NOT (x + y) =  (NOT x) - y"
  by (simp add: not_add_distrib)

lemma De_Morgan_Law_Extended_9:
  shows "NOT (x - y) =  (NOT x) + y"
  by (simp add: not_diff_distrib)

(*
  2-2 Addition Combined with Logical Operations
*)
lemma acwlo_a:
  shows "-x = (NOT x) + 1"
  using minus_eq_not_plus_1 by auto

lemma acwlo_b:
  shows "-x = NOT (x - 1)"
  using minus_eq_not_minus_1 by blast

lemma acwlo_c:
  shows "NOT x = -x -1"
  using not_eq_complement by blast

lemma acwlo_d:
  shows "- NOT(x) = x + 1"
  by (simp add: minus_eq_not_plus_1)

lemma acwlo_e:
  shows "NOT (-x) = x - 1"
  by (simp add: decr_eq_not_minus)

lemma acwlo_f:
  shows "x + y = x - NOT(y) - 1"
  by (simp add: not_eq_complement)

lemma or_eq_and_plus_xor:
  shows "x OR y = (x XOR y) + (x AND y)"
  using bit_and_iff bit_disjunctive_add_iff bit_eqI bit_or_iff bit_xor_iff
  by (smt (verit, del_insts))


lemma acwlo_g:
  fixes x y::\<open>'a::len word\<close>
  shows "x + y = (x XOR y) + 2*(x AND y)"
  using or_eq_and_plus_xor
  by (metis group_cancel.add2 mult_2 word_plus_and_or)


lemma acwlo_h:
  fixes x y::\<open>'a::len word\<close>
  shows "x + y = (x OR y) + (x AND y)"
  by (simp add: add.commute)

lemma acwlo_i:
  fixes x y::\<open>'a::len word\<close>
  shows "x + y = 2*(x OR y) - (x XOR y)"
  by (metis acwlo_h add_diff_cancel_left' add_diff_eq mult_2
      or_eq_and_plus_xor)

lemma acwlo_j:
  shows "x - y = x + NOT(y) +1"
  by (simp add: minus_eq_not_plus_1)
 
lemma acwlo_k:
  fixes x y::\<open>'a::len word\<close>
  shows "x - y = (x XOR y) - 2 * (NOT(x) AND y)"
  by (metis De_Morgan_Law_Extended_6 acwlo_g bit.compl_eq_compl_iff
      not_diff_distrib)

lemma acwlo_l:
  fixes x y::\<open>'a::len word\<close>
  shows "x - y = (x AND NOT(y)) - (NOT(x) AND y)"
  by (simp add: acwlo_j)

lemma acwlo_m:
  fixes x y::\<open>'a::len word\<close>
  shows "x - y = 2*(x AND NOT(y)) - (x XOR y)"
  by (metis acwlo_k minus_diff_eq word_bw_comms(1,3))

lemma acwlo_n:
  shows "x XOR y = (x OR y) - (x AND y)"
  by (simp add: or_eq_and_plus_xor)

lemma acwlo_o:
  fixes x y::\<open>'a::len word\<close>
  shows "x AND NOT(y) = (x OR y) - y"
  by (simp add: disjunctive_diff_eq_and_not word_ao_dist word_bw_assocs(1))

lemma acwlo_p:
  fixes x y::\<open>'a::len word\<close>
  shows "x AND NOT(y) = x -(x AND y)"
  by (metis (no_types, lifting) bit.conj_disj_distrib bit.de_Morgan_conj
      bit_and_iff disjunctive_diff or.left_neutral word_and_not)

lemma acwlo_q:
  shows "NOT(x - y) = y - x - 1"
  by (simp add: decr_eq_not_minus)

lemma acwlo_r:
  shows "NOT(x - y) = NOT(x) + y"
  by (simp add: not_diff_distrib)

lemma acwlo_s:
  shows "NOT (x XOR y) = (x AND y) - (x OR y) -1"
  by (simp add: acwlo_n acwlo_q)

lemma acwlo_t:
  shows "NOT (x XOR y) = (x AND y) + NOT (x OR y)"
  by (simp add: acwlo_f acwlo_s)

lemma acwlo_u:
  fixes x y::\<open>'a::len word\<close>
  shows "x OR y = (x AND NOT(y)) + y"
  by (simp add: acwlo_o)

lemma acwlo_v:
  fixes x y::\<open>'a::len word\<close>
  shows "x AND y = (NOT(x) OR y) - NOT(x)"
  by (metis acwlo_o and.commute or.commute word_not_not)

(*
  2-3 Inequalities among Logical and Arithmetic Expressions
*)


lemma Ineq_among_logical_and_arithmetic_a:
  fixes x y::\<open>'a::len word\<close>
  shows "x OR y \<ge> max x y "
  by (simp add: le_word_or1 le_word_or2)
  
lemma Ineq_among_logical_and_arithmetic_b:
  fixes x y::\<open>'a::len word\<close>
  shows "x AND y \<le> min x y"
  by (simp add: word_and_le1 word_and_le2) 


lemma Ineq_among_logical_and_arithmetic_c:
  fixes x y::\<open>'a::len word\<close>
  assumes "x + y < 2^LENGTH('a)"
  shows "x OR y \<le> x + y"
  using assms by auto


lemma Ineq_among_logical_and_arithmetic_d_helper:
  fixes x y::\<open>'a::len word\<close>
  assumes "uint x + uint y > 2^LENGTH('a)"
  shows "(uint x + uint y) mod 2^(LENGTH('a)) < uint (x OR y)"
  using assms le_word_or1 uint_arith_simps(1) uint_lt2p uint_plus_if'
      uint_word_ariths(1)
  by (smt (verit))

lemma Ineq_among_logical_and_arithmetic_d:
  fixes x y::\<open>'a::len word\<close>
  assumes "uint x + uint y > 2^LENGTH('a)"
  shows "x OR y > x + y"
  using assms Ineq_among_logical_and_arithmetic_d_helper
  by (metis uint_word_ariths(1) word_less_iff_unsigned)


lemma Ineq_among_logical_and_arithmetic_e:
  fixes x y::\<open>'a::len word\<close>
  shows "max x y - min x y \<le> x XOR y"
  by (metis Ineq_among_logical_and_arithmetic_a Ineq_among_logical_and_arithmetic_b
      acwlo_n bit.xor_def2 max.absorb2 max_min_same(1) min.cobounded1 min_def
      word_and_le2 word_le_minus_mono word_sub_le_iff)

(*
  2-4 Absolute Value Function
*)

lemma sign_bit_mask:
  fixes x::\<open>'a::len word\<close>
  shows "\<forall>i\<in>{..<LENGTH('a)}. 
bit (signed_drop_bit (LENGTH('a)-1) x) i = bit x (LENGTH('a)-1)"
  using bit_signed_drop_bit_iff
  by (smt (verit, del_insts) Nat.lessE add.commute add_cancel_left_right
      add_diff_cancel_left' bit_word.rep_eq less_Suc0 less_Suc_eq_le
      minus_one_property_base_case not_less_eq_eq plus_1_eq_Suc)

lemma sign_bit_mask_value:
  fixes x::\<open>'a::len word\<close>
  shows "signed_drop_bit (LENGTH('a)-1) x = - of_bool (bit x (LENGTH('a)-1))"
  using sign_bit_mask ones zeros by fastforce

lemma sign_bit_mask_as_numeral:
  fixes x::\<open>'a::len word\<close>
  shows "if sint x < 0 then signed_drop_bit (LENGTH('a)-1) x = -1
else signed_drop_bit (LENGTH('a)-1) x = 0"
  using sign_bit_mask_value bit_last_iff
  by (smt (verit, best) One_nat_def diff_zero of_bool_eq(2) of_bool_eq_0_iff
      verit_minus_simplify(3))


lemma abs_1:
  fixes x::\<open>'a::len word\<close>
  assumes "absX = (x XOR (signed_drop_bit (LENGTH('a)-1) x)) - (signed_drop_bit (LENGTH('a)-1) x)"
  shows "if sint x < 0 then absX = -x else absX = x"
  by (metis assms acwlo_a bit.xor_one_right diff_minus_eq_add diff_zero
      sign_bit_mask_as_numeral xor.right_neutral)
 
lemma abs_2:
  fixes x ::\<open>'a::len word\<close>
  assumes "absX = (x + (signed_drop_bit (LENGTH('a)-1) x)) XOR (signed_drop_bit (LENGTH('a)-1) x)"
  shows "if sint x < 0 then absX = -x else absX = x"
  by (metis assms ab_group_add_class.ab_diff_conv_add_uminus acwlo_b
      add_cancel_left_right bit.xor_one_right sign_bit_mask_as_numeral
      word_log_esimps(5))


lemma abs_3:
  fixes x y::\<open>'a::len word\<close>
  assumes "absX = x-((2*x) AND (signed_drop_bit (LENGTH('a)-1) x))"
  shows "if sint x < 0 then absX = -x else absX = x"
  by (metis (no_types, opaque_lifting) diff_eq_diff_eq diff_numeral_special(11)
      diff_right_commute minus_diff_eq mult.commute mult_not_zero assms
      mult_numeral_1_right numeral_One right_diff_distrib sign_bit_mask_as_numeral
      word_bitwise_m1_simps(2) word_bw_comms(1) zero_and_eq)

lemma nabs_1:
  fixes x y::\<open>'a::len word\<close>
  assumes "nabsX = signed_drop_bit (LENGTH('a)-1) x 
- (x XOR (signed_drop_bit (LENGTH('a)-1) x))"
  shows "if sint x < 0 then nabsX = x else  nabsX = -x"
  using abs_1 assms by (metis add.inverse_inverse minus_diff_eq)

lemma nabs_2:
  fixes x y::\<open>'a::len word\<close>
  assumes "nabsX = ((signed_drop_bit (LENGTH('a)-1) x) - x)
XOR (signed_drop_bit (LENGTH('a)-1) x)"
  shows "if sint x < 0 then nabsX  = x else nabsX = -x"
  using assms  De_Morgan_Law_Extended_9 sign_bit_mask_as_numeral
  by (metis add_0 bit.compl_one bit.xor_one_right verit_minus_simplify(3)
      xor.right_neutral)

 
lemma nabs_3:
  fixes x y::\<open>'a::len word\<close>
  assumes "nabsX = ((2*x) AND (signed_drop_bit (LENGTH('a)-1) x))- x"
  shows "if sint x < 0 then nabsX = x
else nabsX = -x "
  using abs_3 assms
  by (metis add.inverse_inverse minus_diff_eq) 

definition word_abs::"'a::len word \<Rightarrow> 'a word" where
  "word_abs x = (x + (signed_drop_bit (LENGTH('a)-1) x)) 
XOR (signed_drop_bit (LENGTH('a)-1) x)"


(*
  2-5 Average of two Integers
*)

lemma floor_avg_no_overflow:
  fixes x y::\<open>'a::len word\<close>
  assumes "uint x + uint y < 2^LENGTH('a)"
  shows "(x+y) div 2 = (x AND y) + drop_bit (1) (x XOR y)"
proof - 
  have s1: "x + y = 2*(x AND y) + (x XOR y)"
    by (metis acwlo_g add.commute)
  hence s2: "uint (x+y) = 2 * uint(x AND y) + uint (x XOR y)"
    by (smt (verit, ccfv_SIG) assms mult_2 uint_arith_simps(1,5) unsigned_less
        word_and_le1 word_and_le2)
  hence s3: "uint (x+y) div 2 = uint (x AND y) + uint (x XOR y) div 2"
    by auto
  hence s4: "uint ((x+y) div 2) = uint (x AND y) + uint (x XOR y) div 2"
    using assms
    by (smt (verit, del_insts) div_by_0 even_two_times_div_two mult_2
    numeral_Bit0_eq_double numeral_One odd_two_times_div_two_succ uint_div
    uint_le_0_iff uint_plus_if' unsigned_1 unsigned_less)
  have s5: "uint (x AND y) + uint (x XOR y) div 2 = uint (x AND y) +uint(drop_bit (1) (x XOR y))"
    by (metis drop_bit_eq_div drop_bit_rec
        power_one_right unsigned_drop_bit_eq)
  have s6:"uint ((x+y) div 2) = uint ((x AND y) + drop_bit (1) (x XOR y) )"
    by (metis s4 s5 uint_add_lem unsigned_less)
  thus ?thesis
    using word_uint_eq_iff by blast
qed

lemma floor_avg_int:
  fixes x y :: int 
  shows "(x+y) div 2 = (x AND y) + drop_bit (1) (x XOR y)"
  by (smt (verit) One_nat_def drop_bit_eq_div even_two_times_div_two
      odd_two_times_div_two_succ or_eq_and_plus_xor plus_and_or
      power_one_right)

lemma ceil_avg_int:
  fixes x y :: int 
  shows "(x+y) div 2 + (x+y) mod 2 = (x OR y) - drop_bit (1) (x XOR y)"
  by (smt (verit) One_nat_def drop_bit_eq_div even_two_times_div_two mod2_eq_if
      odd_two_times_div_two_succ or_eq_and_plus_xor plus_and_or
      power_one_right)

lemma get_sign_bit_using_drop_bit:
  fixes x:: \<open>'a::len word\<close>
  shows "drop_bit (LENGTH('a) - 1) x = of_bool (bit x (LENGTH('a) - 1))" 
proof -
  have property1:"\<forall>i\<in>{1..<LENGTH('a)}.\<not>(bit (drop_bit (LENGTH('a) - 1) x) i)"
    by (metis (no_types, opaque_lifting) add.commute[of "LENGTH(_) - 1"]
        add.commute[of "1"] add_0 add_diff_cancel_left'[of "1"]
        add_diff_cancel_left'[of _ "1"] atLeastLessThan_iff[of _ "1" "LENGTH(_)"]
        bit_drop_bit_eq[of "_ + (LENGTH(_) - 1)" "x::'a word"]
        bit_imp_le_length[of "x::'a word" "_ + _"] diff_le_self[of "Suc _"]
        gr0_conv_Suc less_Suc_eq[of "0"] less_diff_conv[of "0" "0"]
        less_diff_conv[of _ "1" "1"] less_diff_conv[of _ "LENGTH(_)"] not_one_le_zero
        o_apply[of "bit (x::'a word)" "(+) (LENGTH(_) - 1)"] plus_1_eq_Suc
        zero_diff)
  have property2:"bit (drop_bit (LENGTH('a) - 1) x) 0 = bit x (LENGTH('a) - 1)"
    by (simp add: bit_word_iff_drop_bit_and)
  have horner:"drop_bit (LENGTH('a) - 1) x 
= (\<Sum>i = 0..<LENGTH('a). push_bit i (of_bool (bit (drop_bit (LENGTH('a) - 1) x) i)))"
    using to_horner_sum by auto
  have "\<forall>i\<in>{1..<LENGTH('a)}. (of_bool (bit (drop_bit (LENGTH('a) - 1) x) i)) = 0"
    using property1 of_bool_eq_0_iff by blast
  hence zerobits:"(\<Sum>i = 1..<LENGTH('a). push_bit i (of_bool (bit (drop_bit (LENGTH('a) - 1) x) i))) = 0"
    by simp
  have "drop_bit (LENGTH('a) - 1) x 
= push_bit 0 (of_bool (bit (drop_bit (LENGTH('a) - 1) x) 0)) 
+ (\<Sum>i = 1..<LENGTH('a). push_bit i (of_bool (bit (drop_bit (LENGTH('a) - 1) x) i)))"
    using horner by (simp add: sum.atLeast_Suc_lessThan)
  hence "drop_bit (LENGTH('a) - 1) x = push_bit 0 (of_bool (bit (drop_bit (LENGTH('a) - 1) x) 0))"
    using zerobits
    by (metis (mono_tags, lifting) add.commute comm_monoid_add_class.add_0)
  thus ?thesis
    using property2 by auto
qed

lemma towards_0_correction_avg:
  fixes x y :: \<open>'a::len word\<close>
  assumes "correction = drop_bit (LENGTH('a) - 1) ((x AND y) + drop_bit (1) (x XOR y)) AND (x XOR y)"
  shows "if (bit ((x AND y) + drop_bit (1) (x XOR y)) (LENGTH('a)- 1)) 
\<and> odd (x+y) then correction = 1
else correction = 0"
proof -
  have T:"drop_bit (LENGTH('a) - 1) ((x AND y) + drop_bit (1) (x XOR y))
= of_bool (bit ((x AND y) + drop_bit (1) (x XOR y)) (LENGTH('a) - 1))"
    using get_sign_bit_using_drop_bit by blast
  have XOR: "odd (x+y)\<longrightarrow> bit (x XOR y) 0
\<and> even (x+y)\<longrightarrow> \<not> bit (x XOR y) 0"
    by (simp add: bit_0 even_xor_iff)
  thus ?thesis using T XOR
    by (smt (verit, ccfv_threshold) assms and.commute and_one_eq bit.conj_zero_left
        even_add even_xor_iff mod2_eq_if of_bool_eq(1,2)) 
qed

lemma avg_special_case_1:
  shows "(x+y) div 2 = drop_bit 1 (x+y)" 
  by (simp add: drop_bit_eq_div)

lemma avg_special_case_2:
  fixes x y :: int
  shows "(x+y) div 2 = x + drop_bit 1 (y-x)"
  by (simp add: drop_bit_eq_div) 

(* 
  2-6 Sign Extension
*)
lemma sign_extension_2:
  fixes x :: \<open>'a::len word\<close>
  fixes k :: nat
  assumes "k < LENGTH('a)" "signEx = (((x AND mask (k+1))XOR push_bit k 1) - push_bit k 1)"
  shows "(\<forall>i\<in>{..<k}.bit signEx i  = bit x i)
\<and> (\<forall>i\<in>{k..<LENGTH('a)}. bit signEx i = bit x k)"
proof -
  have ANDmask:"(\<forall>i\<in>{..k}. bit (x AND mask (k+1)) i = bit x i)
\<and> (\<forall>i\<in>{k+1 ..<LENGTH('a)}. \<not> bit (x AND mask (k+1)) i)"
    using assms bit_and_iff
    by (metis Suc_eq_plus1 lessThan_Suc_atMost lessThan_atLeast0 take_bit_eq_mask
        take_bit_property)
  have XORpb:"(\<forall>i\<in>{..<k}. bit ((x AND mask (k+1))XOR push_bit k 1) i = bit x i)
\<and> bit ((x AND mask (k+1))XOR push_bit k 1) k = (\<not>bit x k)
\<and> (\<forall>i\<in>{k+1 ..<LENGTH('a)}. \<not> bit ((x AND mask (k+1))XOR push_bit k 1) i)"
    using bit_xor_iff ANDmask
    by (metis (no_types, lifting) Suc_eq_plus1 assms(1) bit_and_iff bit_exp_iff
        bit_mask_iff kth_power_minus_one_property less_Suc_eq linorder_not_less
        mask_eq_exp_minus_1 nat_less_le possible_bit_word push_bit_of_1)
  have notpb:"(\<forall>i\<in>{..<k}. bit (NOT(push_bit k (1::'a word))) i)
\<and> \<not> bit (NOT(push_bit k (1::'a word))) k
\<and> (\<forall>i\<in>{k+1 ..<LENGTH('a)}. bit (NOT(push_bit k (1::'a word))) i)"
    using push_bit_1_property assms bit_not_iff by auto
  have negeq:"(\<forall>i\<in>{..<k}.\<not> bit (NOT(push_bit k (1::'a word))+1) i)
\<and>  bit (NOT(push_bit k (1::'a word))+1) k
\<and> (\<forall>i\<in>{k+1 ..<LENGTH('a)}. bit (NOT(push_bit k (1::'a word))+1) i)"
    by (meson assms is_rightmost_unset_def lessThan_iff notpb
        plus_one_property_helper)
  have negpb:"(\<forall>i\<in>{..<k}.\<not> bit (-(push_bit k (1::'a word))) i)
\<and> (\<forall>i\<in>{k..<LENGTH('a)}. bit (-(push_bit k (1::'a word))) i)"
    using negeq acwlo_a
    by (metis Suc_eq_plus1 atLeastLessThan_iff le_eq_less_or_eq not_less_eq_eq
        verit_comp_simplify1(3)) 

  have pos: "\<not> bit x k \<longrightarrow> ?thesis"
    using XORpb assms
    by (smt (z3) Suc_eq_plus1 acwlo_a acwlo_p and.commute bit_and_iff
        bit_iff_and_push_bit_not_eq_0 bit_imp_possible_bit bit_mask_iff bit_not_iff
        bit_push_bit_iff bit_xor_iff cancel_comm_monoid_add_class.diff_cancel
        diff_add_cancel kth_power_minus_one_property less_Suc_eq mask_eq_exp_minus_1
        minus_diff_eq nat_less_le not_diff_distrib push_bit_of_1
        uminus_add_conv_diff) 

  have f1:"bit x k \<longrightarrow>(\<forall>i\<in>{..<k}. bit ((x AND mask (k+1)) XOR push_bit k 1) i = bit x i)
\<and> (\<forall>i\<in>{k..<LENGTH('a)}. \<not> bit ((x AND mask (k+1))XOR push_bit k 1) i)"
    using XORpb
    by (metis atLeastLessThan_iff less_iff_succ_less_eq nat_less_le)
  have f2:"bit x k \<longrightarrow> (\<forall>i\<in>{..<k}.bit (((x AND mask (k+1))XOR push_bit k 1) - push_bit k 1) i  = bit x i)
\<and> (\<forall>i\<in>{k..<LENGTH('a)}. bit (((x AND mask (k+1))XOR push_bit k 1) - push_bit k 1) i)"
    using f1 negpb bit_disjunctive_add_iff
    by (smt (z3) XORpb acwlo_a add.commute and.commute and.idem and.left_commute
        bit.conj_xor_distrib2 bit_iff_and_push_bit_not_eq_0 bit_xor_iff
        disjunctive_add_eq_xor mask_1 mask_eq_exp_minus_1 not_diff_distrib
        push_bit_mask_eq push_bit_of_1 uminus_add_conv_diff)
  hence neg:"bit x k \<longrightarrow> ?thesis"
    using assms(2) by blast
  thus ?thesis using pos neg by auto
qed

lemma sign_extension_3:
  fixes x :: \<open>'a::len word\<close>
  fixes k :: nat
  assumes "k < LENGTH('a)" "signEx =  ((x AND mask k)-(x AND push_bit k 1))"
  shows "(\<forall>i\<in>{..<k}.bit signEx i = bit x i)
\<and> (\<forall>i\<in>{k..<LENGTH('a)}. bit signEx i = bit x k)"
proof -
  have ANDmask:"(\<forall>i\<in>{..<k}. bit (x AND mask k) i = bit x i)
\<and> (\<forall>i\<in>{k..<LENGTH('a)}. \<not> bit (x AND mask k) i)"
    using assms bit_and_iff bit_mask_iff
    by (metis bit_take_bit_iff lessThan_iff take_bit_eq_mask 
        take_bit_property)
  have ANDpb:"(\<forall>i\<in>{..<k}. \<not> bit (x AND push_bit k 1) i)
\<and> bit (x AND push_bit k 1) k = bit x k
\<and> (\<forall>i\<in>{k+1 ..<LENGTH('a)}. \<not> bit (x AND push_bit k 1) i)"
    using assms push_bit_1_property bit_and_iff
    by (metis atLeastLessThan_iff bit_push_bit_iff lessThan_iff less_iff_succ_less_eq
        linorder_not_less)
  have notpb: "(\<forall>i\<in>{..<k}. bit (NOT(x AND push_bit k 1)) i)
\<and> bit (NOT(x AND push_bit k 1)) k \<noteq> bit x k
\<and> (\<forall>i\<in>{k+1 ..<LENGTH('a)}. bit (NOT(x AND push_bit k 1)) i)" 
    using ANDpb
    by (metis assms(1) atLeastLessThan_iff bit_not_iff impossible_bit
        kth_power_minus_one_property linorder_not_le nat_le_linear
        possible_bit_word)
  have negeq_1: "\<not>bit x k \<longrightarrow> NOT(x AND push_bit k 1) + 1 = 0"
    by (simp add: bit_iff_and_push_bit_not_eq_0)
  have negeq_2:"bit x k \<longrightarrow> (\<forall>i\<in>{..<k}.\<not> bit (NOT(x AND push_bit k 1) + 1) i)
\<and> bit (NOT(x AND push_bit k 1) + 1) k
\<and> (\<forall>i\<in>{k+1 ..<LENGTH('a)}. bit (NOT(x AND push_bit k 1) + 1) i)"
    using notpb plus_one_property_helper assms is_rightmost_unset_def by blast
  have negeq: "(\<forall>i\<in>{..<k}.\<not> bit (NOT(x AND push_bit k 1) + 1) i)
\<and> (\<forall>i\<in>{k..<LENGTH('a)}. bit (NOT(x AND push_bit k 1) + 1) i = bit x k)"
    using negeq_1 negeq_2
    by (metis (no_types, opaque_lifting) atLeastLessThan_iff
        bit_iff_and_push_bit_not_eq_0 less_iff_succ_less_eq linorder_not_less
        nat_neq_iff word_log_esimps(7))
  have negpb:"(\<forall>i\<in>{..<k}.\<not> bit (-(x AND push_bit k 1)) i)
\<and> (\<forall>i\<in>{k..<LENGTH('a)}. bit (-(x AND push_bit k 1)) i = bit x k)"
    using negeq acwlo_a by metis
  thus ?thesis using negpb ANDmask bit_disjunctive_add_iff assms
    by (smt (verit, del_insts) De_Morgan_Law_Extended_1 acwlo_p and.commute
        bit.compl_eq_compl_iff bit.compl_one bit_iff_and_push_bit_not_eq_0 bit_or_iff
        bot_bool_def cancel_comm_monoid_add_class.diff_cancel decr_eq_not_minus
        diff_zero mask_1 mask_eq_exp_minus_1 minus_diff_eq minus_eq_not_minus_1
        not_diff_distrib not_eq_complement notpb push_bit_of_1
        uminus_add_conv_diff)
qed

lemma sign_extension_1:
  fixes x :: \<open>'a::len word\<close>
  fixes k :: nat
  assumes "k < LENGTH('a)" "signEx = ((x XOR push_bit k 1)AND mask (k+1)) - push_bit k 1"
  shows "(\<forall>i\<in>{..<k}. bit signEx i = bit x i)
\<and> (\<forall>i\<in>{k..<LENGTH('a)}. bit signEx i = bit x k)"
proof - 
  have XOR :"(\<forall>i\<in>{..<k}.bit (x XOR push_bit k 1) i  = bit x i)
\<and> bit (x XOR push_bit k 1) k = (\<not>bit x k)"
    using push_bit_1_property bit_xor_iff assms
    by (metis bit_push_bit_iff lessThan_iff not_less)
  have XORAND:"(\<forall>i\<in>{..<k}.bit ((x XOR push_bit k 1) AND mask (k+1)) i  = bit x i)
\<and> bit ((x XOR push_bit k 1)AND mask (k+1)) k = (\<not>bit x k)
\<and> (\<forall>i\<in>{k+1 ..<LENGTH('a)}.\<not> bit ((x XOR push_bit k 1)AND mask (k+1)) i)"
    using XOR bit_and_iff
    by (metis (no_types, lifting) Suc_eq_plus1 bit_imp_possible_bit bit_mask_iff
        kth_power_minus_one_property less_Suc_eq linorder_not_less mask_eq_exp_minus_1
        nat_less_le possible_bit_word push_bit_of_1)

  have notpb:"(\<forall>i\<in>{..<k}. bit (NOT(push_bit k (1::'a word))) i)
\<and> \<not> bit (NOT(push_bit k (1::'a word))) k
\<and> (\<forall>i\<in>{k+1 ..<LENGTH('a)}. bit (NOT(push_bit k (1::'a word))) i)"
    using push_bit_1_property assms bit_not_iff by auto
  have negeq:"(\<forall>i\<in>{..<k}.\<not> bit (NOT(push_bit k (1::'a word))+1) i)
\<and>  bit (NOT(push_bit k (1::'a word))+1) k
\<and> (\<forall>i\<in>{k+1 ..<LENGTH('a)}. bit (NOT(push_bit k (1::'a word))+1) i)"
    using plus_one_property_helper assms notpb is_rightmost_unset_def
    by blast
  have negpb:"(\<forall>i\<in>{..<k}.\<not> bit (-(push_bit k (1::'a word))) i)
\<and> (\<forall>i\<in>{k..<LENGTH('a)}. bit (-(push_bit k (1::'a word))) i)"
    using negeq acwlo_a
    by (metis Suc_eq_plus1 atLeastLessThan_iff le_eq_less_or_eq not_less_eq_eq
        verit_comp_simplify1(3)) 
    
  have neg:"bit x k \<longrightarrow> ?thesis"
    by (smt (verit, del_insts) Suc_eq_plus1 assms XORAND acwlo_a add_diff_cancel
        bit_and_iff bit_disjunctive_add_iff bit_mask_iff bit_not_iff diff_add_cancel
        less_Suc_eq mask_eq_exp_minus_1 minus_diff_eq negpb push_bit_of_1
        uminus_add_conv_diff)
  have pos:"\<not> bit x k \<longrightarrow> ?thesis"
    by (smt (verit, del_insts) add.commute and.commute and.left_idem assms
        bit.conj_xor_distrib2 mask_1 push_bit_mask_eq sign_extension_2)
  thus ?thesis using pos neg by auto
qed

(* 
  2-7 Shift right signed from unsigned
*)

lemma signed_right_shift_4:
  fixes x::\<open>'a::len word\<close>
  fixes n :: nat
  assumes "n < LENGTH('a)" 
  shows "signed_drop_bit n x = drop_bit n x OR 
(push_bit (LENGTH('a)-1 - n) (-(drop_bit (LENGTH('a)-1) x)))"
proof -
  have signed_drop:"(\<forall>i\<in>{..<LENGTH('a) - n}. 
bit (signed_drop_bit n x) i = bit x (i+n))
\<and> (\<forall>i\<in>{LENGTH('a) - n..<LENGTH('a)}. 
bit (signed_drop_bit n x) i = bit x (LENGTH('a) - 1))"
    using bit_signed_drop_bit_iff assms
    by (smt (verit, ccfv_SIG) One_nat_def add.commute atLeastLessThan_iff
        lessThan_iff linorder_not_le)

  have base:"(\<forall>i\<in>{..<LENGTH('a)-n}. bit (drop_bit n x) i = bit x (i+n))
\<and> (\<forall>i\<in>{LENGTH('a)-n..<LENGTH('a)}.\<not> bit (drop_bit n x) i)"
    by (metis atLeastLessThan_iff bit_iff_and_drop_bit_eq_1 bit_imp_le_length
        drop_bit_drop_bit leD less_diff_conv)

  have f1_neg:"bit x (LENGTH('a) - 1)\<longrightarrow> (drop_bit (LENGTH('a)-1) x) = (1::'a word) "
    by (metis get_sign_bit_using_drop_bit of_bool_def)
  have f2_neg:"bit x (LENGTH('a) - 1) \<longrightarrow> -(drop_bit (LENGTH('a)-1) x) = (-1::'a word)"
    using f1_neg by presburger
  have f3_neg:"(\<forall>i\<in>{..<LENGTH('a) -n - 1}.
\<not> bit (push_bit (LENGTH('a)- 1 - n) (-1 ::'a word)) i)
\<and> (\<forall>i\<in>{LENGTH('a)-n - 1..<LENGTH('a)}.
bit (push_bit (LENGTH('a)- 1 - n) (-1 ::'a word)) i)"
    by (simp add: bit_minus_exp_iff push_bit_minus) 
  have f4_neg:"bit x (LENGTH('a) - 1) \<longrightarrow> 
(\<forall>i\<in>{..<LENGTH('a) -n - 1}.
\<not> bit (push_bit (LENGTH('a)- 1 - n) (-(drop_bit (LENGTH('a)-1) x))) i)
\<and> (\<forall>i\<in>{LENGTH('a)-n - 1..<LENGTH('a)}.
bit (push_bit (LENGTH('a)- 1 - n) (-(drop_bit (LENGTH('a)-1) x))) i)"
    using f3_neg f2_neg by presburger
  have f5_neg:"bit x (LENGTH('a) - 1) \<longrightarrow> 
(\<forall>i\<in>{..<LENGTH('a)- 1 - n}. bit (drop_bit n x OR 
(push_bit (LENGTH('a)-1 - n) (-(drop_bit (LENGTH('a)-1) x)))) i = bit x (i+n))
\<and> (\<forall>i\<in>{LENGTH('a)- 1 - n..<LENGTH('a)}. bit (drop_bit n x OR 
(push_bit (LENGTH('a)-1 - n) (-(drop_bit (LENGTH('a)-1) x)))) i)"
    using f4_neg base bit_or_iff
    by (smt (verit) bit_iff_and_drop_bit_eq_1 diff_commute drop_bit_drop_bit)
  have f6_neg:"bit x (LENGTH('a) - 1) \<longrightarrow> 
bit (drop_bit n x OR 
(push_bit (LENGTH('a)-1 - n) (-(drop_bit (LENGTH('a)-1) x)))) 
(LENGTH('a) -1 - n) = bit x (LENGTH('a) - 1)"
    using f5_neg by simp
  have f7_neg:"bit x (LENGTH('a) - 1) \<longrightarrow> 
(\<forall>i\<in>{..<LENGTH('a) - n}. bit (drop_bit n x OR 
(push_bit (LENGTH('a)-1 - n) (-(drop_bit (LENGTH('a)-1) x)))) i = bit x (i+n))
\<and> (\<forall>i\<in>{LENGTH('a) - n..<LENGTH('a)}. bit (drop_bit n x OR 
(push_bit (LENGTH('a)-1 - n) (-(drop_bit (LENGTH('a)-1) x)))) i)"
    using f5_neg f6_neg
    by (smt (verit, del_insts) One_nat_def Suc_pred bit_drop_bit_eq bit_imp_le_length
        bit_minus_exp_iff bit_or_iff bit_push_bit_iff bit_signed_drop_bit_iff
        comp_apply f1_neg len_gt_0 less_Suc_eq less_diff_conv linorder_not_le
        possible_bit_word push_bit_minus push_bit_of_1 signed_drop)
  have neg:"bit x (LENGTH('a) - 1) \<longrightarrow> ?thesis"
    using f7_neg signed_drop
    by (metis atLeastLessThan_iff bit_word_eqI lessThan_iff linorder_not_le)

  have f1_pos:"\<not> bit x (LENGTH('a)-1) \<longrightarrow> 
(drop_bit (LENGTH('a)-1) x) = 0 "
    using drop_bit_eq_zero_iff_not_bit_last
    by (metis One_nat_def)
  have f2_pos:"\<not> bit x (LENGTH('a) - 1) \<longrightarrow> 
(\<forall>i\<in>{..<LENGTH('a) - n}. bit (drop_bit n x OR 
(push_bit (LENGTH('a)-1 - n) (-(drop_bit (LENGTH('a)-1) x)))) i = bit x (i+n))
\<and> (\<forall>i\<in>{LENGTH('a) - n..<LENGTH('a)}. \<not> bit (drop_bit n x OR 
(push_bit (LENGTH('a)-1 - n) (-(drop_bit (LENGTH('a)-1) x)))) i)"
    using base f1_pos by auto
  have f3_pos:"\<not> bit x (LENGTH('a) - 1) \<longrightarrow> (\<forall>i\<in>{..<LENGTH('a) - n}. 
bit (signed_drop_bit n x) i = bit x (i+n))
\<and> (\<forall>i\<in>{LENGTH('a) - n..<LENGTH('a)}. 
\<not> bit (signed_drop_bit n x) i)"
    using signed_drop by blast
  have pos:"\<not> bit x (LENGTH('a)-1) \<longrightarrow> ?thesis "
    using f2_pos f3_pos bit_word_eqI
    by (metis atLeastLessThan_iff lessThan_iff linorder_not_le) 
  show ?thesis using neg pos by auto
qed

lemma signed_right_shift_5:
  fixes x::\<open>'a::len word\<close>
  fixes n :: nat
  assumes "n < LENGTH('a)" 
  shows "signed_drop_bit n x = drop_bit n (x XOR (-(drop_bit (LENGTH('a)-1) x)))
 XOR (-(drop_bit (LENGTH('a)-1) x)) "
proof -
  have signed_drop:"(\<forall>i\<in>{..<LENGTH('a) - n}. 
bit (signed_drop_bit n x) i = bit x (i+n))
\<and> (\<forall>i\<in>{LENGTH('a) - n..<LENGTH('a)}. 
bit (signed_drop_bit n x) i = bit x (LENGTH('a) - 1))"
    using bit_signed_drop_bit_iff assms
    by (smt (verit, ccfv_SIG) One_nat_def add.commute atLeastLessThan_iff
        lessThan_iff linorder_not_le)

  have base:"(\<forall>i\<in>{..<LENGTH('a)-n}. bit (drop_bit n x) i = bit x (i+n))
\<and> (\<forall>i\<in>{LENGTH('a)-n..<LENGTH('a)}.\<not> bit (drop_bit n x) i)"
    by (metis atLeastLessThan_iff bit_iff_and_drop_bit_eq_1 bit_imp_le_length
        drop_bit_drop_bit leD less_diff_conv)

  have T_neg:"bit x (LENGTH('a)-1) \<longrightarrow> -(drop_bit (LENGTH('a)-1) x) = -1"
    by (metis get_sign_bit_using_drop_bit of_bool_def)
  have T_pos:"\<not> bit x (LENGTH('a)-1) \<longrightarrow> -(drop_bit (LENGTH('a)-1) x) = 0"
    using drop_bit_eq_zero_iff_not_bit_last by auto
  have f1_neg:"bit x (LENGTH('a)-1) \<longrightarrow> (\<forall>i\<in>{..<LENGTH('a)}. 
bit (x XOR (-(drop_bit (LENGTH('a)-1) x))) i= (\<not> bit x i))"
    using bit_xor_iff T_neg using ones by blast
  have f1_pos:"\<not>bit x (LENGTH('a)-1) \<longrightarrow> (\<forall>i\<in>{..<LENGTH('a)}. 
bit (x XOR (-(drop_bit (LENGTH('a)-1) x))) i=  bit x i)"
    using bit_xor_iff T_pos using zeros by blast

  have f2_both:"(\<forall>i\<in>{..<LENGTH('a)-n}. 
bit  (drop_bit n (x XOR (-(drop_bit (LENGTH('a)-1) x)))) i = bit (x XOR (-(drop_bit (LENGTH('a)-1) x))) (i+n))"
    by (simp add: bit_iff_and_drop_bit_eq_1)

  have f3_neg:"bit x (LENGTH('a)-1) \<longrightarrow>(\<forall>i\<in>{..<LENGTH('a)-n}. 
bit  (drop_bit n (x XOR (-(drop_bit (LENGTH('a)-1) x)))) i =(\<not> bit x (i+n)))
\<and> (\<forall>i\<in>{LENGTH('a)-n..<LENGTH('a)}.
\<not> bit (drop_bit n (x XOR (-(drop_bit (LENGTH('a)-1) x)))) i)"
    using f2_both f1_neg lessThan_iff less_diff_conv
    by (metis drop_bit_take_bit eq_length_take_bit take_bit_property)
  have f4_neg:"bit x (LENGTH('a)-1)\<longrightarrow>
(\<forall>i\<in>{..<LENGTH('a) - n}. 
bit (drop_bit n (x XOR (-(drop_bit (LENGTH('a)-1) x))) XOR (-(drop_bit (LENGTH('a)-1) x))) i = bit x (i+n))
\<and> (\<forall>i\<in>{LENGTH('a) - n..<LENGTH('a)}. 
bit (drop_bit n (x XOR (-(drop_bit (LENGTH('a)-1) x))) XOR (-(drop_bit (LENGTH('a)-1) x))) i)"
    using f3_neg T_neg
    by (metis bit_imp_le_length bit_xor_iff f1_neg lessThan_iff signed_drop)
  have f5_neg:"bit x (LENGTH('a)-1)\<longrightarrow>
(\<forall>i\<in>{..<LENGTH('a) - n}. 
bit (drop_bit n (x XOR (-(drop_bit (LENGTH('a)-1) x))) XOR (-(drop_bit (LENGTH('a)-1) x))) i = bit x (i+n))
\<and> (\<forall>i\<in>{LENGTH('a) - n..<LENGTH('a)}. 
bit (drop_bit n (x XOR (-(drop_bit (LENGTH('a)-1) x))) XOR (-(drop_bit (LENGTH('a)-1) x))) i = bit x (LENGTH('a)-1))"
    using f4_neg  by blast
  have neg: "bit x (LENGTH('a)-1)\<longrightarrow> ?thesis"
    using f5_neg signed_drop
    by (metis atLeastLessThan_iff bit_word_eqI lessThan_iff linorder_not_le)

  have f3_pos:"\<not> bit x (LENGTH('a)-1) \<longrightarrow>(\<forall>i\<in>{..<LENGTH('a)-n}. 
bit  (drop_bit n (x XOR (-(drop_bit (LENGTH('a)-1) x)))) i =bit x (i+n))
\<and> (\<forall>i\<in>{LENGTH('a)-n..<LENGTH('a)}.
\<not> bit (drop_bit n (x XOR (-(drop_bit (LENGTH('a)-1) x)))) i)"
    using f2_both f1_pos lessThan_iff less_diff_conv
    by (metis T_pos base word_log_esimps(5))
  have f4_pos:"\<not>bit x (LENGTH('a)-1)\<longrightarrow>
(\<forall>i\<in>{..<LENGTH('a) - n}. 
bit (drop_bit n (x XOR (-(drop_bit (LENGTH('a)-1) x))) XOR (-(drop_bit (LENGTH('a)-1) x))) i = bit x (i+n))
\<and> (\<forall>i\<in>{LENGTH('a) - n..<LENGTH('a)}. 
\<not> bit (drop_bit n (x XOR (-(drop_bit (LENGTH('a)-1) x))) XOR (-(drop_bit (LENGTH('a)-1) x))) i)"
    using f3_pos T_pos
    by (metis bit_imp_le_length bit_xor_iff f1_pos lessThan_iff)
  have f5_pos:"\<not> bit x (LENGTH('a)-1)\<longrightarrow>
(\<forall>i\<in>{..<LENGTH('a) - n}. 
bit (drop_bit n (x XOR (-(drop_bit (LENGTH('a)-1) x))) XOR (-(drop_bit (LENGTH('a)-1) x))) i = bit x (i+n))
\<and> (\<forall>i\<in>{LENGTH('a) - n..<LENGTH('a)}. 
bit (drop_bit n (x XOR (-(drop_bit (LENGTH('a)-1) x))) XOR (-(drop_bit (LENGTH('a)-1) x))) i = bit x (LENGTH('a)-1))"
    using f4_pos  by blast
  have pos: "\<not>bit x (LENGTH('a)-1)\<longrightarrow> ?thesis"
    using f5_pos signed_drop
    by (metis atLeastLessThan_iff bit_word_eqI lessThan_iff linorder_not_le)

  show ?thesis 
    using neg pos by auto
qed

(*
  2-8 Sign function
*)
lemma sign_helper:
  fixes x::\<open>'a::len word\<close>
  shows "sint x > 0 \<longrightarrow> bit (-x) (LENGTH('a)-1)"
proof -
  have last_bit: "sint x > 0 \<longrightarrow> \<not> bit x (LENGTH('a)-1)"
    by (simp add: bit_last_iff)
  have NOTx: "sint x > 0 \<longrightarrow> bit (NOT x) (LENGTH('a)-1)"
    using last_bit by (simp add: bit_not_iff)
  hence "sint x > 0 \<longrightarrow> bit (NOT x + 1) (LENGTH('a)-1)"
    by (metis One_nat_def Suc_lessI add.commute add_0 add_Suc atLeastLessThan_iff
        bit_imp_le_length diff_Suc_Suc diff_zero last_bit less_eq_decr_length_iff
        minus_eq_not_plus_1 negative_property order_less_irrefl
        signed_eq_0_iff)
  hence neg: "sint x > 0 \<longrightarrow> bit (-x) (LENGTH('a)-1)"
    by (simp add: acwlo_a)
  thus ?thesis
    by (simp add: get_sign_bit_using_drop_bit)
qed

lemma sign_1:
  fixes x::\<open>'a::len word\<close>
  assumes "sign = signed_drop_bit (LENGTH('a)-1) x OR drop_bit (LENGTH('a)-1) (-x) "
  shows "if sint x < 0 then sign  = -1
else if sint x = 0 then  sign = 0
else sign = 1"
  using sign_bit_mask_as_numeral bit_or_iff assms
  by (smt (verit, ccfv_threshold) add.inverse_neutral drop_bit_of_bool
      get_sign_bit_using_drop_bit of_bool_eq(1,2) sign_helper signed_eq_0_iff
      word_bitwise_m1_simps(4) word_log_esimps(9))

lemma sign_2:
  fixes x::\<open>'a::len word\<close>
  assumes "sign = (- drop_bit (LENGTH('a)-1) x) OR drop_bit (LENGTH('a)-1) (-x)"
  shows "if sint x < 0 then sign  = -1
else if sint x = 0 then sign = 0
else sign = 1"
  by (metis assms get_sign_bit_using_drop_bit sign_1 sign_bit_mask_value)

(* 
  2-9 Three value compare function
*)
lemma cmp_1:
  fixes x y::\<open>'a::len word\<close>
  assumes "cmp = ((of_bool (x > y))::int) - ((of_bool (x < y))::int)"
  shows "if x < y then  cmp  = -1
else if  x = y then   cmp = 0
else x > y \<longrightarrow> cmp = 1"
  using assms by (simp add: order_less_imp_not_less)

lemma cmp_2:
  fixes x y::\<open>'a::len word\<close>
  assumes "cmp =  ((of_bool (x \<ge> y))::int) - ((of_bool (x \<le> y))::int)"
  shows "if x < y then cmp  = -1
else if  x = y then   cmp = 0
else x > y \<longrightarrow>   cmp = 1"
  using assms by (simp add: order_less_imp_not_less)

(*
  2–10 Transfer of Sign Function
*)
lemma ISIGN_1:
  fixes x y::\<open>'a::len word\<close>
  assumes "ISIGN = ( word_abs(x) XOR signed_drop_bit (LENGTH('a)-1) y)
- signed_drop_bit (LENGTH('a)-1) y "
  shows "if sint y < 0 then ISIGN  = - word_abs x
else ISIGN = word_abs x"
  using acwlo_a assms 
  by (metis bit.xor_one_right diff_minus_eq_add diff_zero sign_bit_mask_as_numeral
      xor.right_neutral)

lemma ISIGN_2:
  fixes x y::\<open>'a::len word\<close>
  assumes "ISIGN = (word_abs(x) + signed_drop_bit (LENGTH('a)-1) y)
XOR signed_drop_bit (LENGTH('a)-1) y"
  shows "if sint y < 0 then ISIGN  = - word_abs x
else  ISIGN = word_abs x"
  by (metis assms add_uminus_conv_diff minus_eq_not_minus_1 sign_bit_mask_as_numeral
      verit_sum_simplify word_bitwise_m1_simps(6) xor.commute
      xor.right_neutral)


lemma ISIGN_helper:
  fixes x y::\<open>'a::len word\<close>
  shows "if sint y < 0 then signed_drop_bit (LENGTH('a) - 1) (x XOR y) 
= - of_bool (\<not> bit x (LENGTH('a) - 1))
else signed_drop_bit (LENGTH('a) - 1) (x XOR y) 
= - of_bool (bit x (LENGTH('a) - 1))"
  using bit_xor_iff bit_last_iff sign_bit_mask_value
  by (smt (verit, best) One_nat_def)

lemma ISIGN_3:
  fixes x y::\<open>'a::len word\<close>
  assumes "ISIGN = (x XOR signed_drop_bit (LENGTH('a) - 1) (x XOR y))
- signed_drop_bit (LENGTH('a) - 1) (x XOR y)"
  shows "if sint y < 0 then ISIGN  = - word_abs x
else  ISIGN = word_abs x"
  using ISIGN_helper assms abs_2 word_abs_def
  by (smt (verit) add.inverse_inverse add_diff_eq add_neg_numeral_special(8)
      bit.xor_compl_right bit.xor_one_right minus_eq_not_minus_1 not_diff_distrib
      of_bool_eq(1,2) signed_eq_0_iff uminus_add_conv_diff
      verit_minus_simplify(3))

lemma ISIGN_4:
  fixes x y::\<open>'a::len word\<close>
  assumes "ISIGN =  (x + signed_drop_bit (LENGTH('a) - 1) (x XOR y))
XOR signed_drop_bit (LENGTH('a) - 1) (x XOR y)"
  shows "if sint y < 0 then  ISIGN = - word_abs x
else ISIGN  = word_abs x"
  using ISIGN_helper word_abs_def abs_2 assms 
  by (smt (verit, ccfv_SIG) ISIGN_3 add.commute add.inverse_neutral
      bit.xor_one_right not_add_distrib sign_bit_mask_as_numeral uminus_add_conv_diff
      xor.right_neutral)

(*
  2–11 Decoding a “Zero Means 2**n” Field
*)


lemma encode_zero_2n:
  fixes x::\<open>'a::len word\<close>
  assumes "x \<le> 2^(LENGTH('a) - 2)" 
  shows "if x = 2^(LENGTH('a)-2) then x AND mask (LENGTH('a)-2) = 0
else x AND mask (LENGTH('a)-2) = x"
  by (metis assms less_mask_eq mod_word_self word_le_less_eq word_log_esimps(7)
      word_mod_2p_is_mask word_zero_le)

lemma decode_helper:
  fixes x::int
  fixes n::nat
  assumes "x <  2^n" "x>0"
  shows "x OR (-(2^n)) = x - 2^n"
  using assms bit_take_bit_iff less_le_not_le
      take_bit_int_eq_self_iff
  by (metis bit_minus_exp_iff diff_conv_add_uminus disjunctive_add)

lemma decode_zero_eq_2n_1:
  fixes x::\<open>'a::len word\<close>
  shows "if x=0 then ( ((uint x)-1) AND (mask LENGTH('a)) ) + 1 = 2^LENGTH('a) 
else  (((uint x)-1) AND (mask LENGTH('a))) + 1 = uint x"
  using mask_eq_exp_minus_1
  by (smt (verit, ccfv_threshold) AND_upper1 OR_upper and.left_commute
      and.right_neutral plus_and_or uint_sub_lt2p unsigned_0 unsigned_minus_1_eq_mask
      word_eq_iff_unsigned)



lemma decode_zero_eq_2n_2:
  fixes x::\<open>'a::len word\<close>
  shows "if x=0 then  ( ((uint x)+mask LENGTH('a)) AND (mask LENGTH('a)) ) + 1 = 2^LENGTH('a) 
else  (((uint x)+mask LENGTH('a)) AND (mask LENGTH('a))) + 1 = uint x"
  by (metis (no_types, opaque_lifting) add_uminus_conv_diff decode_zero_eq_2n_1
      take_bit_eq_mask uint_1_eq uint_word_of_int_eq unsigned_minus_1_eq_mask
      word_add_def word_sub_wi)

lemma decode_zero_eq_2n_3:
  fixes x::\<open>'a::len word\<close>
  shows "if x=0 then ( ((uint x)-1) OR (-(2^LENGTH('a))) ) + 2^LENGTH('a)+ 1 = 2^LENGTH('a) 
else  ( ((uint x)-1) OR (-(2^LENGTH('a))) ) + 2^LENGTH('a)+ 1= uint x"
  by (smt (verit) bit.disj_one_left decode_helper mask_eq_exp_minus_1 or.commute
      or.right_neutral uint_sub_lt2p unsigned_eq_0_iff
      unsigned_minus_1_eq_mask)

lemma decode_zero_eq_2n_4:
  fixes x::\<open>'a::len word\<close>
  shows "if x=0 then ( ((uint(x+mask LENGTH('a))) ) OR (-(2^LENGTH('a))) ) + 2^LENGTH('a)+ 1 = 2^LENGTH('a) 
else  ( ((uint(x+mask LENGTH('a)))) OR (-(2^LENGTH('a))) ) + 2^LENGTH('a)+ 1= uint x"
  by (smt (verit, ccfv_threshold) add_cancel_left_left decode_helper
      inc_mask_eq_exp mask_eq_exp_minus_1 or.left_neutral uint_le_0_iff uint_plus_if'
      unsigned_0 unsigned_1 word_exp_length_eq_0 word_of_int_uint)

lemma decode_zero_eq_2n_5:
  fixes x::\<open>'a::len word\<close>
  shows "if x=0 then ( ((uint(x+mask LENGTH('a))) ) OR (2^LENGTH('a)) ) - 2^LENGTH('a)+ 1 = 2^LENGTH('a) 
else  ( ((uint(x+mask LENGTH('a)))) OR (2^LENGTH('a)) ) - 2^LENGTH('a) + 1= uint x"
  by (smt (z3) add_uminus_conv_diff and.commute and.left_commute
      decode_zero_eq_2n_2 decode_zero_eq_2n_4 diff_0 mask_0 mask_eq_exp_minus_1
      plus_and_or take_bit_eq_mask uint_0_iff uint_word_arith_bintrs(2) unsigned_1
      unsigned_minus_1_eq_mask word_exp_length_eq_0)

lemma decode_zero_eq_2n_6:
  fixes x::\<open>'a::len word\<close>
  shows "if x=0 then ( ((uint x)-1) AND (2^LENGTH('a)) ) + uint x = 2^LENGTH('a) 
else  ( ((uint x)-1) AND (2^LENGTH('a)) ) + uint x= uint x"
  by (smt (verit) and.left_commute and.right_neutral and_zero_eq bit.compl_one
      bit_0_eq decode_zero_eq_2n_1 of_bool_eq(2) of_nat_eq_id push_bit_0_id
      take_bit_eq_mask uint_word_of_int_eq unsigned_0 unsigned_1
      word_of_int_2p_len)

lemma decode_zero_eq_2n_7:
  fixes x::\<open>'a::len word\<close>
  shows "if x=0 then 2^LENGTH('a) - uint (-x AND mask LENGTH('a)) = 2^LENGTH('a) 
else  2^LENGTH('a) - uint (-x AND mask LENGTH('a)) = uint x"
  by (smt (verit, best) add.inverse_neutral and.right_neutral mask_full
      minus_diff_commute uint_0_iff uint_sub_if' unsigned_greater_eq)

lemma decode_zero_eq_2n_8:
  fixes x::\<open>'a::len word\<close>
  shows "if x=0 then -((-uint(x)) OR (-(2^LENGTH('a)))) = 2^LENGTH('a) 
else -((-uint(x)) OR (-(2^LENGTH('a)))) = uint x"
  by (smt (z3) add.inverse_unique add_neg_numeral_special(8) and_mask_mod_2p
      bit.de_Morgan_disj decode_zero_eq_2n_1 decode_zero_eq_2n_7 decr_eq_not_minus
      minus_eq_not_plus_1 uint_1_eq uint_word_ariths(8) uint_word_of_int
      unsigned_minus_1_eq_mask)
(*
2–12 Comparison Predicates
*)
lemma comparison_predicates_x_eq_y_1:
  fixes x y ::\<open>'a::len word\<close>
  assumes "cmp = drop_bit (LENGTH('a) - 1) (word_abs (x-y) - 1)"
  shows "if x = y then  cmp = 1
else cmp = 0"
  using word_abs_def get_sign_bit_using_drop_bit assms
  by (smt (z3) One_nat_def acwlo_b add_diff_cancel_left' add_diff_eq
      bit.xor_one_right bit_last_iff bit_not_iff_eq
      cancel_comm_monoid_add_class.diff_cancel drop_bit_of_0 eq_iff_diff_eq_0
      of_bool_eq(2) sign_bit_mask_value sign_helper signed_eq_0_iff
      uminus_add_conv_diff xor.right_neutral)

lemma comparison_predicates_x_eq_y_2:
  fixes x y ::\<open>'a::len word\<close>
  assumes "cmp =  drop_bit (LENGTH('a) - 1) (NOT ((x - y) OR (y - x))) "
  shows "if x = y then cmp = 1
else cmp = 0"
  using assms
  by (metis (no_types, lifting) ext One_nat_def abs_2 acwlo_b bit_not_iff_eq
      bit_or_iff comparison_predicates_x_eq_y_1 drop_bit_eq_zero_iff_not_bit_last
      minus_diff_eq or_eq_0_iff verit_minus_simplify(3) word_abs_def)


lemma comparison_predicates_x_neq_y:
  fixes x y ::\<open>'a::len word\<close>
  assumes "cmp = drop_bit (LENGTH('a) - 1) ((x - y) OR (y - x))"
  shows "if x = y then cmp = 0
else cmp = 1"
  using assms comparison_predicates_x_eq_y_2
  by (smt (verit, ccfv_threshold) One_nat_def bit_last_iff bit_or_iff diff_self
      get_sign_bit_using_drop_bit minus_diff_eq of_bool_eq(1,2) sign_helper
      signed_eq_0_iff)










  


  
 



end 
end